/* Pure operations for the unsaved, editable side of a Git diff.
   `edits` is keyed by the row's index in `diff.rows`; null means a right-only
   addition was removed by Revert Block. */

const hasEdit = (edits, gIdx) => Object.prototype.hasOwnProperty.call(edits || {}, gIdx);

export function isDiffDirty(rows, edits) {
	if (!rows || !edits) return false;
	for (const gIdx in edits) {
		const row = rows[gIdx];
		if (!row) continue;
		const original = row.right ? row.right.text : null;
		if (edits[gIdx] !== original) return true;
	}
	return false;
}

/* Reconstruct the complete working-tree file from original right-side rows
   plus unsaved edits. Rows without a right side are not file lines. */
export function serializeDiffDraft(rows, edits) {
	const lines = [];
	(rows || []).forEach((row, gIdx) => {
		if (hasEdit(edits, gIdx)) {
			if (edits[gIdx] != null) lines.push(edits[gIdx]);
		} else if (row.right) {
			lines.push(row.right.text);
		}
	});
	return lines.join('\n');
}

/* Mark every right-side row in an inclusive range as removed. Rows without a
   right side need no edit because serialization already omits them. */
export function deleteDiffRows(rows, edits, range) {
	const start = range && range.lo;
	const end = range && range.hi;
	if (!Array.isArray(rows) || !Number.isInteger(start) || !Number.isInteger(end)
		|| start < 0 || end < start || end >= rows.length) return null;
	const next = { ...(edits || {}) };
	for (let i = start; i <= end; i++) {
		if (rows[i] && rows[i].right) next[i] = null;
	}
	return next;
}

/* Replace every row in an inclusive change range with its left-side text.
   Returns a new edits object, or null when the range is not a valid block. */
export function applyBlockRevert(rows, edits, range) {
	const start = range && range.start;
	const end = range && range.end;
	if (!Array.isArray(rows) || !Number.isInteger(start) || !Number.isInteger(end)
		|| start < 0 || end < start || end >= rows.length) return null;
	const next = { ...(edits || {}) };
	for (let i = start; i <= end; i++) {
		const row = rows[i];
		if (!row || row.kind === 'context') return null;
		if (row.left) next[i] = row.left.text;
		else if (row.right) next[i] = null;
	}
	return next;
}
