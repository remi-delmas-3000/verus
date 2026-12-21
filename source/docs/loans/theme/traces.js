// Hand-worked, fixed schedules from chapters 5 and 9. Each step describes
// the state after that event, or the pre-state when a guard forbids it.
// The surrounding Markdown contains the full non-interactive derivation.
(() => {
    "use strict";

    const ordinary = [
        ["Enter m", "Reserved", "Protected", "Future", "No tag yet",
            "A creation read establishes the mutable argument M."],
        ["Enter s", "Conflicted", "Protected", "Frozen", "Protected",
            "The shared argument's creation read is foreign to M. The body has yet to start."],
        ["Read through S", "Conflicted", "Protected", "Frozen", "Protected",
            "A second read through S leaves the conflict in place."],
    ];
    const after = ordinary.concat([
        ["Return m", "Conflicted", "Protected", "Frozen", "Protected",
            "The return path descends from M. No write has activated M."],
        ["Release both protectors", "Conflicted", "Unprotected", "Frozen", "Unprotected",
            "Both end accesses are reads. Clearing protection permits a later activation."],
        ["Write through the result", "Active", "Unprotected", "Disabled", "Unprotected",
            "Allowed. The write is own for M and disables S. Nobody reads through S again."],
    ]);
    const during = ordinary.concat([
        ["Try to write through M", "Conflicted", "Protected", "Frozen", "Protected",
            "Forbidden. A protected conflicted reservation cannot activate. The call stops here."],
    ]);

    function release(write) {
        const kind = write ? "Write" : "Read";
        const state = write ? "Active" : "Reserved";
        const end = write ? "Disabled" : "Reserved";
        return [
            ["Enter with T", "Reserved", "Read", "Future", "No tag yet",
                "T protects element 1. Retagging the argument already reads its byte."],
            [write ? "Write back 7 through T" : "Read 7 through T", state, kind, "Future", "No tag yet",
                write ? "The contents are still 7. T now records a write." :
                    "The contents are still 7. T records only a read."],
            ["Create W on element 0", state, kind, "Reserved", "Unprotected",
                "W has not touched element 1. At that byte its permission is Reserved in both branches."],
            ["Release T", state, kind, end, "Unprotected",
                write ? "An implicit write disables the sibling W at element 1. The byte still contains 7." :
                    "An implicit read leaves the unprotected sibling W Reserved at element 1."],
            ["Try to write 4 through W", write ? state : "Disabled", kind,
                write ? end : "Active", "Unprotected",
                write ? "Forbidden. W was disabled on release and cannot perform the store." :
                    "Allowed. W activates and its foreign write disables the now unprotected T."],
        ];
    }

    function make(tag, text, cls) {
        const node = document.createElement(tag);
        if (text) node.textContent = text;
        if (cls) node.className = cls;
        return node;
    }

    function mount(id, title, leftName, rightName, choices) {
        const root = document.getElementById(id);
        if (!root) return;
        let position = 0;
        const selector = make("select");
        for (const name of Object.keys(choices)) selector.add(new Option(name, name));
        const label = make("label", title);
        label.append(selector);
        const panel = make("div", "", "trace-panel");
        panel.setAttribute("aria-live", "polite");
        panel.setAttribute("aria-atomic", "true");
        const step = make("span", "", "trace-count");
        const event = make("strong", "", "trace-event");
        const tree = make("div", "", "trace-tree");
        const nodes = [leftName, rightName].map(name => {
            const branch = make("div", "", "trace-branch");
            const permission = make("strong");
            const note = make("span");
            branch.append(make("span", name, "trace-name"), permission, note);
            tree.append(branch);
            return [permission, note];
        });
        const detail = make("p");
        const origin = make("span", id === "loan-trace" ? "Scalar x" : "Element 1", "trace-origin");
        const top = make("div", "", "trace-top");
        top.append(step, event);
        panel.append(top, origin, tree, detail);
        const controls = make("div", "", "trace-controls");
        const prev = make("button", "← Back");
        const next = make("button", "Next →");
        prev.type = next.type = "button";
        controls.append(prev, next);

        function render() {
            const rows = choices[selector.value];
            position = Math.min(position, rows.length - 1);
            const [name, p, a, q, b, why] = rows[position];
            step.textContent = String(position + 1) + " / " + rows.length;
            event.textContent = name;
            nodes[0][0].textContent = p;
            nodes[0][1].textContent = id === "release-trace" ? "History · " + a : a;
            nodes[1][0].textContent = q;
            nodes[1][1].textContent = b;
            detail.textContent = why;
            prev.disabled = position === 0;
            next.disabled = position === rows.length - 1;
        }
        prev.addEventListener("click", () => { position--; render(); });
        next.addEventListener("click", () => { position++; render(); });
        selector.addEventListener("change", render);
        root.append(label, panel, controls);
        render();
        root.hidden = false;
    }

    mount("loan-trace", "When is the write?", "M · mutable", "S · shared", {
        "After return": after, "Inside the call": during,
    });
    mount("release-trace", "Earlier access through T", "T · argument", "W · sibling", {
        "Write back": release(true), "Read only": release(false),
    });
})();
