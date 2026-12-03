/* Shared editor-tab semantics.
   Both views must always agree: OpenEditorTabs.vue (the tab strip) and
   OpenEditors.vue (Explorer's "Open Editors") enumerate the SAME `editorTabs`
   list, and a search editor is an ordinary tab there — `{ kind: 'search',
   label }` — even though it has no file path. */

export function baseName(path) {
	const p = String(path || '');
	const i = p.lastIndexOf('/');
	return i >= 0 ? p.slice(i + 1) : p;
}

/* Tab title: files show their basename, the search editor shows "Search: …". */
export function tabLabel(tab) {
	if (!tab) return '';
	return tab.kind === 'search' ? (tab.label || 'Search') : baseName(tab.path);
}

/* Which tab is the active one. Search-editor tabs carry their own `active`
   flag (several can be open at once, one per query); a file tab is active only
   while no search editor is shown. */
export function tabActive(tab, selected, searchEditorActive) {
	if (tab && tab.kind === 'search') return !!tab.active;
	if (searchEditorActive || !selected) return false;
	return selected.path === tab.path &&
		(tab.kind === 'plain' ? !!selected.plain : !selected.plain);
}

/* A tab whose file was deleted from disk (never applies to the search tab). */
export function tabMissing(tab, missingPaths) {
	return !!(tab && tab.kind !== 'search' && missingPaths && missingPaths[tab.path]);
}
