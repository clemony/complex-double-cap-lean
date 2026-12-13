"""Typeset the two review notes as three PDF pages with ReportLab and DejaVu fonts."""
import argparse
import os
from pathlib import Path
import re
from xml.sax.saxutils import escape

from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph

os.environ["SOURCE_DATE_EPOCH"] = "1797163200"
doc = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("fonts", type=Path, help="Directory of DejaVu TTF files")
args = parser.parse_args()
for short, face in (("Text", "Serif"), ("TextBold", "Serif-Bold"), ("Italic", "Serif-Italic"),
                    ("Sans", "Sans"), ("Label", "Sans-Bold"), ("Code", "SansMono")):
    pdfmetrics.registerFont(TTFont(short, str(args.fonts / ("DejaVu" + face + ".ttf"))))
pdfmetrics.registerFontFamily("Text", normal="Text", bold="TextBold", italic="Italic",
                              boldItalic="TextBold")
pdfmetrics.registerFontFamily("Code", normal="Code", bold="Code", italic="Code", boldItalic="Code")
W, H = A4
L = 50
R = W - L
width = R - L
ink = "#162E3E"
teal = "#006863"
quiet = "#475F6A"
rule = "#9EB4B7"
c = Canvas(str(doc / "complex-double-cap-lean-review.pdf"), pagesize=A4, invariant=1, pageCompression=1)
project_title = (doc / "INTRODUCTION.md").read_text().splitlines()[0].removeprefix("# ")
c.setTitle(project_title)
c.setAuthor("Independent review project")
c.setSubject("Technical introduction and specialist reading guide for proof revision 0354011")
c.setCreator("Independent review project")


def label(x, y, s, font="Sans", size=8, color=quiet, right=False):
    c.setFillColor(HexColor(color))
    c.setFont(font, size)
    (c.drawRightString if right else c.drawString)(x, y, s)


def line(y):
    c.setStrokeColor(HexColor(rule))
    c.setLineWidth(.55)
    c.line(L, y, R, y)


def markup(s, size):
    s = escape(s)
    for tag in ("sup", "sub"):
        s = s.replace("&lt;" + tag + "&gt;", f'<{tag} size="{size*.72:.2f}">')
        s = s.replace("&lt;/" + tag + "&gt;", f"</{tag}>")
    def link(m):
        word, url = m.groups()
        if url.startswith("https:"):
            return f'<link href="{url}" color="{teal}">{word}</link>'
        if ".lean" in word:
            return f'<font name="Label" size="{size*.91:.2f}" color="{teal}">{word}</font>'
        return word
    s = re.sub(r"\[([^]]+)\]\(([^)]+)\)", link, s)
    s = re.sub(r"\*\*(.+?)\*\*", r"<b>\1</b>", s)
    s = re.sub(r"`([^`]+)`", lambda m: f'<font name="Code" size="{size*.90:.2f}" color="{ink}">' +
               m[1] + '</font>', s)
    return s


def body(chunk, fs, lh, gap, section_gap):
    rows = []
    for s in chunk.strip().split("\n\n")[1:]:
        s = s.strip()
        if s.startswith("## "):
            rows.append((s[3:], section_gap))
            continue
        eq = s.startswith("> ")
        sz = fs + (1.3 if eq else 0)
        text = markup(s[2:] if eq else s, sz)
        if eq:
            text = re.sub(r" {3,}", "&#160;"*5, text)
        style = ParagraphStyle("line", fontName="Text", fontSize=sz, textColor=HexColor(ink),
                               leading=(lh+2 if eq else lh), alignment=1 if eq else 0,
                               splitLongWords=False, allowWidows=False, spaceShrinkage=0)
        p = Paragraph(text, style)
        _, h = p.wrap(width, H)
        if any(x.extraSpace < -.1 for x in p.blPara.lines if hasattr(x, 'extraSpace')):
            raise ValueError("Overfull paragraph " + s[:42])
        rows.append((p, h, gap, eq))
    return rows


def draw_page(i, chunk, settings):
    title = chunk.splitlines()[0].removeprefix("# ")
    c.bookmarkPage(f"page{i}")
    c.addOutlineEntry(title, f"page{i}", level=0)
    label(L,H-38,"COMPLEX-DOUBLE-CAP-LEAN   /   INDEPENDENT REVIEW", "Label",8.5,teal)
    label(R,H-38,["TECHNICAL INTRODUCTION    /    1 OF 2","TECHNICAL INTRODUCTION    /    2 OF 2",
                 "SPECIALIST GUIDE"][i-1], "Sans",8.3,quiet,True)
    line(H-48)
    lines = title.replace(" — ", "\n— ").splitlines()
    size = min(23.3, width / max(pdfmetrics.stringWidth(s, "Text", 1) for s in lines))
    for row, part in enumerate(lines):
        label(L, H-84-25*row, part, "Text", size if row == 0 else 18.5, ink if row == 0 else teal)
    y = H-100-25*(len(lines)-1)
    for j, row in enumerate(body(chunk, *settings)):
        if len(row)==2:
            s, section_gap = row
            if j: y -= section_gap
            label(L,y-12,s,"Label",11.5,teal)
            y -= 19.5
        else:
            p,h,gap,eq = row
            if eq:
                c.setFillColor(HexColor("#ECF4F3"))
                c.rect(L, y-h-11, width, h+11, stroke=0, fill=1)
                y -= 5
            p.drawOn(c, L, y-h)
            y -= h + gap + (6 if eq else 0)
    print("Page", i, "bottom y", round(y,2))
    line(46)
    label(L,29,"AI-assisted research    /    13 December 2026    /    Lean 4.36.0    /    Proof 0354011",
          "Sans",8.1,quiet)
    label(R,29,f"{i}   /   3","Label",8.4,teal,True)
    c.showPage()
    return y


intro = (doc/"INTRODUCTION.md").read_text().strip().split("<!-- page -->")
pages = [*intro, (doc/"REVIEW_GUIDE.md").read_text()]
settings = [(10.45,14.75,8.0,5.5), (10.45,14.75,8.0,5.5), (10.45,14.75,8.0,5.5)]
bottoms = [draw_page(i, s.strip(), settings[i-1]) for i,s in enumerate(pages,1)]
c.save()
if min(bottoms) < 46:
    raise SystemExit("Text reaches the footer. Adjust layout before distributing.")
