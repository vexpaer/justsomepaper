"""Pair-profile PPT chamber data and exact reciprocal-dimension endpoints."""
def geometry(x,y):
    E=1+2*x+y*y
    r1=x*x*y*y
    r2=x*x*y
    r3=x*y*y
    r4=(x*x*(1+y*y)+2*x*y*y)/E
    a=(2*x*y-x+y)/(2+x-y)
    b=(x*x*(1+y*y)+2*x*y)/(1+2*x*y+y*y)
    c=(x*y*y+2*x*y+y*y)/(1+x+2*y)
    d=(2*x*x*y*y+2*x*x*y+x*x+2*x*y*y+4*x*y+y*y)/(x*x+4*x*y+2*x+y*y+2*y+2)
    f=x*x*y*y+x*x-x*y**3-3*x*y*y+3*x*y+x-y**3-y
    return (x,y,r1,r2,r3,r4,a,b,c,d,f)

def partition(x,y,r1,r2,r3,r4,a,b,c,d,f):
    return (0,r1,r2,r3,r4,x,y*y,x*y,a,b,c,d)

U=list(range(9,18))
I0=[1,3,5,7,9,11,13,15,17]
C4=[11,13,14,15,16,17]
I4=[1,3,5,7,9,11]
C5=[13,14,15,16,17]
I5=[1,3,5,9,11]
C6=[13,14,16,17]
I6=[1,3,5,9]
CX=[14,16,17]
IX=[1,3,9]
I7=[1,3,5,7,9]
I8=[1,3,5,9,17]
CQ=[14,15,16,17]
CR=[11,13,14,16,17]
CS=[11,14,16,17]
IS=[1,3,9,17]
# label, dimension grid, required sign of f (0 = either), endpoint ids, free columns, tight rows.
charts=[
    ('I',0,0,0,1,U,I0),
    ('II',0,0,1,2,U[1:],I0[:-1]),
    ('III',0,0,2,3,U[2:],I0[:-2]),
    ('A1',1,0,3,4,C4,I4),
    ('A2',1,0,4,5,C5,I5),
    ('B1',2,0,3,4,C4,I4),
    ('B2',2,0,4,6,C5,I5),
    ('B3',2,0,6,10,C6,I6),
    ('B4',2,0,10,5,CX,IX),
    ('C1',3,0,3,4,C4,I4),
    ('C2',3,0,4,7,C5,I7),
    ('C-3',3,-1,7,9,C5,I8),
    ('C-4',3,-1,9,10,CQ,I6),
    ('C-5',3,-1,10,5,CX,IX),
    ('C+3',3,1,7,8,C5,I8),
    ('C+4',3,1,8,10,CR,I8),
    ('C+5',3,1,10,11,CS,IS),
    ('C+6',3,1,11,5,CX,IX),
]
