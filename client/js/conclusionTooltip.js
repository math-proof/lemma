import { katex } from './katex.js';
import { form_post } from './http.js';

// Leave space for the browser's link destination overlay.
export const previewBottom = () => innerHeight - 44;

function positionConclusion(el, rect, list, above) {
    const bottom = previewBottom();
    const width = el.offsetWidth;
    const height = el.offsetHeight;
    const right = list ? innerWidth - list.right - 14 : 0;
    const left = list ? list.left - 14 : 0;
    const side = Math.max(right, left);
    const beside = side >= width * 0.55;
    const availableWidth = beside ? side : innerWidth - 16;
    let low = 8;
    let high = bottom;
    if (list && beside) {
        if (above) high = Math.min(high, list.bottom);
        else low = Math.max(low, list.top);
    } else if ((!above && bottom - rect.bottom >= height + 6) ||
               (rect.top < height + 14 && bottom - rect.bottom > rect.top)) {
        low = rect.bottom + 6;
    } else {
        high = rect.top - 6;
    }
    // If the preferred side is too short, use the full safe height.
    if (high - low < height * 0.55 && beside) {
        low = 8;
        high = bottom;
    }
    const scale = Math.min(1, availableWidth / width, (high - low) / height);
    const x = beside ? (right >= left ? list.right + 6 : list.left - width * scale - 6)
        : Math.max(8, Math.min(rect.left, innerWidth - width * scale - 8));
    el.style.transformOrigin = 'top left';
    el.style.transform = `scale(${scale})`;
    el.style.left = x + 'px';
    el.style.top = Math.max(low, Math.min(rect.top, high - height * scale)) + 'px';
}

// One delegated listener per hierarchy or flyout, regardless of its row count.
const cleanup = new WeakMap();

export const vConclusion = {
    mounted(container) {
        let active, tooltip;
        function dismiss() {
            active = null;
            tooltip?.remove();
            tooltip = null;
        }

        async function preview(event) {
            const link = event.target.closest('a[data-lemma], a.result-title');
            if (!link || event.pointerType === 'touch') return;
            const module = link.dataset.lemma || link.dataset.clipboardText;
            if (!module) return;
            dismiss();
            const request = active = {};
            try {
                const { latex } = await form_post('request/conclusion', { module });
                if (active !== request || !latex || !link.isConnected) return;
                const el = tooltip = document.createElement('div');
                el.className = 'hierarchy-tooltip';
                el.setAttribute('role', 'tooltip');
                katex.render(latex, el, { displayMode: true, throwOnError: false, strict: false });
                document.body.append(el);
                const rect = link.getBoundingClientRect();
                const list = link.closest('.hierarchy-list')?.getBoundingClientRect();
                positionConclusion(el, rect, list, container.classList.contains('above'));
            } catch (error) {
                if (active === request) dismiss();
                console.warn('Cannot preview lemma', error);
            }
        }

        container.addEventListener('pointerover', preview);
        container.addEventListener('pointerout', dismiss);
        window.addEventListener('scroll', dismiss, true);
        cleanup.set(container, () => {
            dismiss();
            container.removeEventListener('pointerover', preview);
            container.removeEventListener('pointerout', dismiss);
            window.removeEventListener('scroll', dismiss, true);
        });
    },
    unmounted(container) {
        cleanup.get(container)?.();
        cleanup.delete(container);
    },
};
