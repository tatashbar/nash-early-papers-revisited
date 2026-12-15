"""Independent checks of Nash and Shapley, A Simple Three-Person Poker Game,
printed pp. 106–107, 116. Python 3.9+, standard library, exact integer payoffs.
All plans follow the order in the p. 107 table, High then Low at each history.
Full plans include duplicate representations of unreachable choices.
"""
from itertools import product
from fractions import Fraction as Q

PAGES = (("","PBB","PBP","PPB"),("B","P","PPBB","PPBP"),("BB","BP","PB","PP"))
DEALS = tuple(product("LH",repeat=3))
PLANS = tuple("".join(p) for p in product("10",repeat=8))
H = "10"*4   # bet on High, pass or fold on Low
NO1 = "00" + "10"*3
NO2 = "10" + "00" + "10"*2
BOTH2 = "10" + "11" + "10"*2
BOTH3 = "10"*3 + "11"
def check(test,label):
    if not test:
        raise ArithmeticError(label)

# Each information set is indexed by a public betting history and the private card.
# Build game-tree nodes, with net payoffs at the leaves, using only the rules on p. 106.
def build(deal,history="",bettors=()):
    if history=="PPP":
        return (0,0,0)
    if "B" in history and len(history)==history.index("B")+3:
        best=min(deal[i] for i in bettors)  # H precedes L
        wins=tuple(i for i in bettors if deal[i]==best)
        pot=6+2*len(bettors)  # ante and bet both 2
        check(pot%len(wins)==0,"fractional chip in this normalization")
        net=tuple((pot//len(wins) if i in wins else 0)-2-2*(i in bettors)
                     for i in range(3))
        check(sum(net)==0,"chip conservation")
        return net
    seat=len(history)%3
    index=2*PAGES[seat].index(history)+(deal[seat]=="L")
    return seat,index,build(deal,history+"P",bettors),build(deal,history+"B",bettors+(seat,))

TREES=tuple(build(d) for d in DEALS)
def payoff(tree,plans,seat):
    while len(tree)==4:
        i,j,fold,bet=tree
        tree=bet if plans[i][j]=="1" else fold
    return tree[seat]
def total(plans,seat):
    return sum(payoff(t,plans,seat) for t in TREES)
def returns(seat,pair):
    plans=pair[:seat]+(H,)+pair[seat:]
    return tuple(payoff(t,plans,seat) for t in TREES)
def best_outsider(seat,mix):
    def score(p):
        return sum(w*total(pair[:seat]+(p,)+pair[seat:],seat) for w,pair in mix)
    den=8*sum(w for w,pair in mix)
    values=[score(p) for p in PLANS]
    return Q(score(H),den),Q(max(values),den)
def guarantee(seat,mix):
    worst=min(sum(w*total(pair[:seat]+(p,)+pair[seat:],seat) for w,p in mix)
              for pair in product(PLANS,repeat=2))
    return Q(worst,8*sum(w for w,p in mix))
def main():
    print("Ordered equally likely deals:",*map("".join,DEALS))
    print("Independent complete tables per seat:",len(PLANS))
    for seat,pairs in ((1,[(H,H),(NO1,H),(NO1,BOTH3)]),
                       (2,[(H,NO2),(NO1,NO2),(H,BOTH2),(NO1,BOTH2)])):
        for pair in pairs:
            v=returns(seat,pair)
            print("Seat",seat+1,"High-only. Partners",*pair,"per deal",*v,"mean",Q(sum(v),8))
    for seat,label,mix,want in [
        (1,"1+3 printed",[(6,(H,H)),(13,(NO1,H)),(3,(NO1,BOTH3))],Q(5,44)),
        (1,"1+3 repaired",[(6,(H,H)),(3,(NO1,H)),(13,(NO1,BOTH3))],Q(-5,44)),
        (2,"1+2 printed",[(3,(H,NO2)),(1,(NO1,NO2))],Q(3,8)),
        (2,"1+2 repaired",[(3,(H,BOTH2)),(1,(NO1,BOTH2))],Q(1,32))]:
        hi,best=best_outsider(seat,mix)
        print(label,"outsider High-only",hi,"best",best)
        check(hi==best==want,"best response")
    # Lower bounds on outsider values. For seat 2 use epsilon 7/11, zeta 3/11.
    # For 3 use mu 1/4 and xi 3/8. Mixtures below realize those rates.
    for seat,mix,target in [(1,[(1,NO2),(7,H),(3,"10011010")],Q(-5,44)),
                            (2,[(4,H),(2,BOTH3),(1,"10101110"),(1,"10101111")],Q(1,32))]:
        g=guarantee(seat,mix)
        print("Outsider",seat+1,"worst against 65536 joint tables",g)
        check(g==target,"saddle bound")
    # Necessity of the replacement x in 1+3 if all other coefficients stay fixed.
    for p,want in [(H,(32,-64)),("10011010",(-124,128))]:
        sums=[total((u,p,v),1) for u,v in [(H,H),(NO1,H),(NO1,BOTH3)]]
        coef=(6*sums[0]+16*sums[1],16*(sums[2]-sums[1]))
        check(coef==want,"simple affine witness")
        print("1+3 seat 2",p,"sums in branches (1,0),(0,0),(0,1)",sums,"affine coefficients /176",coef)
    low,high=Q(0),Q(1)
    for p in PLANS:
        b=6*total((H,p,H),1)+16*total((NO1,p,H),1)
        slope=16*(total((NO1,p,BOTH3),1)-total((NO1,p,H),1))
        # Require b+slope*x <= 8*22*(-5/44) = -20.
        if slope>0 and Q(-20-b,slope)<high:
            high=Q(-20-b,slope)
            print("1+3 upper constraint",p,b,slope,high)
        elif slope<0 and Q(-20-b,slope)>low:
            low=Q(-20-b,slope)
            print("1+3 lower constraint",p,b,slope,low)
        elif slope==0:
            check(b<=-20,"constant error")
    print("1+3 conditional interval",low,high)
    check(low==high==Q(13,16),"only possible conditional rate")
    # Payoffs to seat 3 versus the four pure opening conventions of player 2.
    # If a linear function of the two rates is tight only at (1,1), it pins both.
    def row(p):
        return [3*total((H,q,p),2)+total((NO1,q,p),2)
                for q in (NO2,H,"10011010",BOTH2)]
    check(row(H)==[12,2,11,1],"only possible opening pair")
    print("1+2 payoff numerators for High-only, denominator 32, openings 00,10,01,11:",row(H))
    for p in PLANS:
        a,b,c,d=row(p)
        check(a+d==b+c,"separate opening rates")
    print("1+2 unique minimizing corner witnessed by",H,"at both opening rates 1")
    print("All exact checks passed.")

if __name__=="__main__":
    main()

