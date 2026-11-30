"""List or extract members of a remote zip with HTTP Range requests, without downloading it all.

usage: zip_range.py list URL
       zip_range.py get URL OUTDIR NAME [NAME ...]
"""
import os
import struct
import sys
import urllib.request
import zlib


def rng(url, a, b):
    req = urllib.request.Request(url, headers={"Range": f"bytes={a}-{b}"})
    with urllib.request.urlopen(req, timeout=120) as r:
        return r.read()


def size(url):
    req = urllib.request.Request(url, method="HEAD")
    with urllib.request.urlopen(req, timeout=60) as r:
        return int(r.headers["Content-Length"])


def central_directory(url):
    n = size(url)
    tail = rng(url, max(0, n - 70000), n - 1)
    i = tail.rfind(b"PK\x05\x06")
    _, _, _, _, total, cd_size, cd_off, _ = struct.unpack("<IHHHHIIH", tail[i:i + 22])
    if cd_off == 0xFFFFFFFF or total == 0xFFFF:  # zip64
        j = tail.rfind(b"PK\x06\x06")
        total, cd_size, cd_off = struct.unpack("<QQQ", tail[j + 32:j + 56])
    cd = rng(url, cd_off, cd_off + cd_size - 1)
    out, p = [], 0
    while p < len(cd) and cd[p:p + 4] == b"PK\x01\x02":
        (method, csize, usize, nlen, xlen, clen, lho) = (
            struct.unpack("<H", cd[p + 10:p + 12])[0], *struct.unpack("<II", cd[p + 20:p + 28]),
            *struct.unpack("<HHH", cd[p + 28:p + 34]), struct.unpack("<I", cd[p + 42:p + 46])[0])
        name = cd[p + 46:p + 46 + nlen].decode("utf-8", "replace")
        extra = cd[p + 46 + nlen:p + 46 + nlen + xlen]
        q = 0
        while q + 4 <= len(extra):  # zip64 extra field
            hid, hl = struct.unpack("<HH", extra[q:q + 4])
            if hid == 1:
                vals = list(struct.unpack("<" + "Q" * (hl // 8), extra[q + 4:q + 4 + 8 * (hl // 8)]))
                if usize == 0xFFFFFFFF: usize = vals.pop(0)
                if csize == 0xFFFFFFFF: csize = vals.pop(0)
                if lho == 0xFFFFFFFF: lho = vals.pop(0)
            q += 4 + hl
        out.append((name, method, csize, usize, lho))
        p += 46 + nlen + xlen + clen
    return out


def get(url, entry, outdir):
    name, method, csize, usize, lho = entry
    hdr = rng(url, lho, lho + 29)
    nlen, xlen = struct.unpack("<HH", hdr[26:30])
    start = lho + 30 + nlen + xlen
    data = rng(url, start, start + csize - 1) if csize else b""
    raw = zlib.decompress(data, -15) if method == 8 else data
    assert len(raw) == usize, (name, len(raw), usize)
    path = os.path.join(outdir, name.replace("\\", "/"))
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "wb") as f:
        f.write(raw)
    return path


if __name__ == "__main__":
    cmd, url = sys.argv[1], sys.argv[2]
    entries = central_directory(url)
    if cmd == "list":
        for name, method, csize, usize, lho in entries:
            print(f"{usize:>12} {name}")
    else:
        outdir, names = sys.argv[3], set(sys.argv[4:])
        for e in entries:
            if e[0] in names:
                print(get(url, e, outdir))
