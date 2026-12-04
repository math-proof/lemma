/* Select the next visible file after a mutation, wrapping to the previous
   file when the staged file was the last entry. */
export function nextChangeFile(files, currentPath) {
	const list = Array.isArray(files) ? files : [];
	if (!list.length) return null;
	const index = list.findIndex((file) => file.path === currentPath);
	if (index < 0) return list[0] || null;
	return list[index + 1] || list[index - 1] || null;
}
