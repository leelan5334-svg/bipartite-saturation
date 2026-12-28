"""Draw the two edge insertions from the worked example. Requires ReportLab."""
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from itertools import product
import os
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont

OUT=Path(__file__).resolve().parent/"blocks.pdf"
W,H=448,142
sz=14
C=canvas.Canvas(str(OUT),pagesize=(W,H),pageCompression=1,invariant=1)
C.setTitle("The two possible orientations in a 7 by 8 host")
C.setAuthor("")
font=Path(os.environ.get("WINDIR","C:/Windows"))/"Fonts"/"arial.ttf"
if not font.is_file():
    font=Path("/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf")
pdfmetrics.registerFont(TTFont("Text",str(font)))
ink,quiet,teal,orange,grid,pale=map(HexColor,("#193345","#566570","#086962","#AA431C","#B0C2C4","#ECF4F2"))
C.setLineCap(1)
def txt(x,y,s,size=9,col=ink,center=True):
    C.setFillColor(col)
    C.setFont("Text",size)
    (C.drawCentredString if center else C.drawString)(x,y,s)
def adj(i,j):
    return i==0 or j==0 or (i==1 and j in (1,2)) or (i>=2 and j>=3 and ((j-3)-(i-2))%5<4)
E={(i,j) for i,j in product(range(7),range(8)) if adj(i,j)}
assert len(E)==36
for offset,header,missing,A,B in (
    (0,"A   Two rows and six columns",(2,1),(0,2),(0,1,3,4,5,6)),
    (224,"B   Six rows and two columns",(1,3),(0,1,2,4,5,6),(0,3))):
    assert set(product(A,B))-E=={missing}
    assert len(A)*len(B)==12
    x=offset+57
    top=112
    txt(offset+112,129,header,10)
    for i in range(7):
        y=top-(i+1)*sz
        txt(x-10,y+4.2,str(i+1),7.7,teal if i in A else quiet)
        for j in range(8):
            u=x+j*sz
            chosen=i in A and j in B
            C.setFillColor(pale if chosen else HexColor("#FFFFFF"))
            C.setStrokeColor(grid)
            C.setLineWidth(.4)
            C.rect(u,y,sz,sz,stroke=1,fill=1)
            cx,cy=u+sz/2,y+sz/2
            if (i,j)==missing:
                C.setLineWidth(1.9)
                C.setStrokeColor(orange)
                C.line(cx-3.3,cy,cx+3.3,cy)
                C.line(cx,cy-3.3,cx,cy+3.3)
            elif (i,j) in E:
                if chosen:
                    C.setFillColor(teal)
                    C.circle(cx,cy,3.5,fill=1,stroke=0)
                else:
                    C.setFillColor(quiet)
                    C.circle(cx,cy,1.6,fill=1,stroke=0)
    for j in range(8):
        txt(x+(j+.5)*sz,top+3.7,str(j+1),7.7,teal if j in B else quiet)
    C.setStrokeColor(ink)
    C.setLineWidth(.85)
    C.rect(x,top-7*sz,8*sz,7*sz,fill=0,stroke=1)
    for a in (1,2):
        C.line(x,top-a*sz,x+8*sz,top-a*sz)
    for b in (1,3):
        C.line(x+b*sz,top,x+b*sz,top-7*sz)
    txt(offset+112,1.8,f"Insert ({missing[0]+1}, {missing[1]+1})",8.8,orange)
C.showPage()
C.save()
print("Verified 36 original edges and both 12-edge rectangles.")
