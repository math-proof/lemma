from models import *
import json
import subprocess
from pathlib import Path

import torch

from patch.core import SequenceClassification
from patch.tree_transformer.input_layer import (
    HeadVocabulary,
    NodeInputLayer,
    vocabulary_from_jsonl,
    walk_heads,
)
from patch.tree_transformer.layers import collate_trees

ROOT = Path(__file__).resolve().parents[2]
TRAINING_JSONL = ROOT / "patch" / "training.jsonl"

# bash run.sh models.bert.lean.instance tree_transformer/


def parse_lean_code(code):
    """Parse Lean source, or accept an already-built `{ head, args }` tree."""
    if isinstance(code, dict):
        return statement_tree(code)
    if not isinstance(code, str):
        raise TypeError("leanCode must be a string or a { head, args } tree")
    text = code.strip()
    if text.startswith("{"):
        return statement_tree(json.loads(text))
    proc = subprocess.run(
        [
            "node",
            "--input-type=module",
            "-e",
            "import { compile } from './server/parser/lean.js';"
            "let buf = '';"
            "process.stdin.setEncoding('utf8');"
            "for await (const chunk of process.stdin) buf += chunk;"
            "const ast = compile(buf);"
            "process.stdout.write(JSON.stringify(ast.toASTFeature()));",
        ],
        input=code,
        text=True,
        cwd=ROOT,
        capture_output=True,
        check=False,
    )
    if proc.returncode:
        raise RuntimeError(proc.stderr.strip() or "Lean parse failed")
    return statement_tree(json.loads(proc.stdout))


def statement_tree(node):
    """Prefer the `LeanColon` of `lemma main` when that node is present."""
    found = find_main_colon(node)
    return found if found is not None else node


def find_main_colon(node):
    if not isinstance(node, dict):
        return None
    head = node.get("head")
    args = node.get("args") or []
    if head == "LeanLemma" and args:
        names = walk_heads(args[1] if len(args) > 1 else None)
        if "main" in names:
            colon = find_head(node, "LeanColon")
            if colon is not None:
                return colon
    for child in args:
        found = find_main_colon(child)
        if found is not None:
            return found
    return None


def find_head(node, name):
    if not isinstance(node, dict):
        return None
    if node.get("head") == name:
        return node
    for child in node.get("args") or []:
        found = find_head(child, name)
        if found is not None:
            return found
    return None


class LeanClassification(SequenceClassification):
    """SequenceClassification wrapper for `TreeTransformerClassifier`."""

    def __init__(self, *args, training=None, config={}, **kwargs):
        super().__init__(*args, training=training, config=config, **kwargs)
        if TRAINING_JSONL.is_file():
            self.vocab = vocabulary_from_jsonl(TRAINING_JSONL)
        else:
            self.vocab = HeadVocabulary()
        self.encoder = NodeInputLayer(
            max(len(self.vocab), 2),
            embed_dim=self.model.config.in_features,
            num_types=self.model.config.num_types,
        )
        self.encoder.eval()

    def encode_lean(self, text):
        tree = parse_lean_code(text)
        batch = collate_trees([tree], self.vocab)
        with torch.no_grad():
            features = self.encoder(
                batch["token_ids"].reshape(-1, batch["token_ids"].shape[-1]),
                batch["lengths"].reshape(-1),
                batch["type_ids"].reshape(-1),
                batch["leaf"].reshape(-1),
            ).reshape(batch["token_ids"].shape[0], batch["token_ids"].shape[1], -1)
        return {
            "features": features,
            "parent": batch["parent"],
            "child_index": batch["child_index"],
            "mask": batch["mask"],
            "type_ids": batch["type_ids"],
        }

    def __call__(self, text=None, text_pair=None, leanCode=None, **kwargs):
        if text is None:
            text = leanCode
        if text is None:
            raise TypeError("LeanClassification needs leanCode")
        if isinstance(text, str) or isinstance(text, dict):
            texts = [text]
            is_single = True
        elif isinstance(text, (tuple, list)):
            texts = list(text)
            is_single = False
        else:
            raise TypeError("leanCode must be a string, tree, or list")

        scores = []
        self.model.eval()
        for item in texts:
            batch = self.encode_lean(item)
            logits = self.forward(
                batch["type_ids"],
                attention_mask=batch["mask"],
                features=batch["features"],
                parent=batch["parent"],
                child_index=batch["child_index"],
            )
            scores.append(logits)
        score = torch.vstack(scores)

        if len(self.id2label) > 1:
            label = [self.id2label[index.item()] for index in score.argmax(-1)]
            if is_single and len(label) == 1:
                label, = label
            return label
        return score[:, 0]


instance = LeanClassification.instance


if __name__ == "__main__":
    model_path = "tree_transformer/"
    print(instance(model_path, model_path=model_path)(text="leanCode"))
    print(instance(model_path, model_path=model_path)("leanCode"))
