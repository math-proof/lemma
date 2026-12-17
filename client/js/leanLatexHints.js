const LATEX_ALIAS_RE = /\\[\w.|<>=^~{} \\+\p{Script=Greek}-]+/u;
const LATEX_COMMIT_CHARS = [' ', '+', '-', '*', '/', '=', '(', ')', ',', ';', ':'];

function latexHintSql(hint) {
	const h = String(hint).replace(/["\\]/g, '');
	return `
with _t as (
  select unicode, jt.latex
  from unicode
  cross join json_table(latex, '$[*]' COLUMNS (latex varchar(255) PATH '$')) as jt
  where jt.latex like binary "${h}%"
),
_longer as (
  select 1 as yes from _t
  where char_length(latex) > char_length("${h}")
  limit 1
)
select unicode, 1 as exact_only
from _t
where latex = binary "${h}" and not exists (select 1 from _longer)
union all
select unicode, 0 as exact_only
from _t
where latex = binary "${h}" and exists (select 1 from _longer)
union all
select
  case when (select count(*) from _t) > 1 then concat('\\\\', _t.latex) else unicode end as unicode,
  0 as exact_only
from _t
where latex != binary "${h}"
order by char_length(unicode)
limit 20`;
}

async function fetchLatexAliasHints(hint) {
	const body = new URLSearchParams();
	body.set('sql', latexHintSql(hint));
	const response = await fetch('request/execute', {
		method: 'POST',
		headers: { 'Content-Type': 'application/x-www-form-urlencoded' },
		body,
	});
	if (!response.ok) return null;
	const rows = await response.json();
	if (!Array.isArray(rows) || !rows.length) return null;
	const exactOnly = rows.length === 1 && Number(rows[0] && rows[0][1]) === 1;
	const list = rows.map((row) => row && row[0]).filter((v) => v != null && v !== '');
	return list.length ? { list, exactOnly } : null;
}

export function leanLatexCompletionSource() {
	return async (context) => {
		const match = context.matchBefore(LATEX_ALIAS_RE);
		if (!match || !match.text.startsWith('\\')) return null;
		let result;
		try {
			result = await fetchLatexAliasHints(match.text.slice(1));
		} catch (err) {
			console.warn('lean latex hint failed', err);
			return null;
		}
		if (!result) return null;
		const from = match.from;
		const to = context.pos;
		const completions = result.list.map((item) => ({
			label: typeof item === 'string' ? item : item.text,
			type: 'keyword',
		}));
		if (completions.length === 1 && result.exactOnly) {
			const insert = completions[0].label;
			context.view.dispatch({
				changes: { from, to, insert },
				selection: { anchor: from + insert.length },
				userEvent: 'input.complete',
			});
			return null;
		}
		return {
			from,
			to,
			filter: false,
			options: completions,
			commitCharacters: LATEX_COMMIT_CHARS,
		};
	};
}
