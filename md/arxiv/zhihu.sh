#!/usr/bin/env bash
set -euo pipefail

if [[ $# -ne 1 || $1 != *.md || ! -f $1 ]]; then
    echo "Usage: $0 path/to/article.md" >&2
    exit 1
fi

source_file=$1
output_file=$source_file.zhihu
repo_root=$(git -C "$(dirname "$0")" rev-parse --show-toplevel)
mkdir -p "$repo_root/tmp"
temporary=$(mktemp "$repo_root/tmp/zhihu.XXXXXXXX")
trap 'rm -f -- "$temporary"' EXIT

# Replace only the local URL prefix. Keep the query, escapes and fragment intact.
sed -E 's@(\]\()((https?://(localhost|127\.0\.0\.1)(:[0-9]+)?)?/(lean/)?)?(\?(lemma|caller)=)@\1http://www.lemma.cn\7@g' \
    -- "$source_file" > "$temporary"
# Validate the public pages before replacing a previous export.
python3 - "$temporary" <<'PY'
import html
import json
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from urllib.parse import parse_qs, quote, unquote, urlsplit

pages = {}
for line_number, line in enumerate(Path(sys.argv[1]).read_text().splitlines(), 1):
    for url in re.findall(r'\]\((https?://www\.lemma\.cn(?:/lean/|/)?\?lemma=[^)]*)\)', line):
        page, _, anchor = url.partition('#')
        pages.setdefault(page, []).append((line_number, unquote(anchor)))

def check(page):
    name = parse_qs(urlsplit(page).query).get('lemma', [''])[0]
    result = subprocess.run(
        ['curl', '-fsSL', '--retry', '1', '--max-time', '15', '--proto', '=http,https',
         quote(page, safe=':/?=&%')], capture_output=True, text=True)
    if result.returncode:
        return result.stderr.strip()
    title = re.search(r'<title>(.*?)</title>', result.stdout, re.S)
    if not title or html.unescape(title[1]) != name.replace('.', '/'):
        return 'Unexpected theorem page title'
    match = re.search(r'"lemma"\s*:\s*\[', result.stdout)
    if not match:
        return 'Missing theorem data'
    lemmas, _ = json.JSONDecoder().raw_decode(result.stdout[match.end()-1:])
    if not lemmas:
        return 'Empty theorem page'
    names = {lemma.get('name') for lemma in lemmas}
    missing = {anchor for _, anchor in pages[page] if anchor and anchor not in names}
    if missing:
        return 'Missing declarations: ' + ', '.join(sorted(missing))

failed = False
with ThreadPoolExecutor(max_workers=4) as pool:
    for page, error in zip(pages, pool.map(check, pages)):
        if error:
            failed = True
            lines = ', '.join(str(i) for i, _ in pages[page])
            print(f'Lines {lines}: {page}: {error}', file=sys.stderr)
if failed:
    sys.exit(1)
print(f'Checked {sum(map(len, pages.values()))} lemma links across {len(pages)} pages.')
PY

mv -- "$temporary" "$output_file"
printf '%s\n' "$output_file"
