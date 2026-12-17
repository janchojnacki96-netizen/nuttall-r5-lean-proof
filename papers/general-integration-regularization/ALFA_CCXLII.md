# Alfa CCXLII · jeden wymierny rachunek dla wszystkich momentów

17 grudnia 2026 · [C4–C5](PLAN_ABC_PO_CXCVIII.md) · [Pierwsza całka](ALFA_CCXLI.md) · [Test minimum](ALFA_CCXLIII.md) · [Program](certify_alfa_ccxliii.py)

**Wynik do audytu.** Przy $s>0$, $0\le\theta<1$, $j\ge1$ połóżmy
$$
 R_{j,\theta}(s)=\int_0^\infty
 \frac{e^{-w}}{s+w}\left(1+\frac ws\right)^\theta
 \frac{\log^{j-1}(1+w/s)}{(j-1)!}\,dw,\qquad \delta=1-\theta.
$$
Są to kolejne całki $e^{-s}s^\theta$ po czasie $\log s$ po wyjęciu tej samej funkcji. Dla $\theta=0$ wracamy do $R_j$ z [CCXXII](ALFA_CCXXII.md). Dla każdego $n\ge1$ konstruujemy $r_{j,n}(s)$, równe zeru dla $j>n$, z własnością
$$
 \boxed{\quad R_{j,\theta}-r_{j,n}>0,\qquad
 \sum_{j\ge1}\delta^{j-1}(R_{j,\theta}-r_{j,n})=
 E_n(s)=\frac{1}{s L_n(-s)}.\quad} \tag{242.1}
$$
Tutaj $L_n(-s)=\sum_{a=0}^n\binom na s^a/a!$. Dla wymiernego $\theta$ wszystkie osłony są funkcjami wymiernymi z wymiernymi współczynnikami. To wspólny błąd nieskończonej listy, także gdy w wyznaczniku występują iloczyny momentów.

## 1. Rozwinięcie ze współczynnikami dodatnimi

Niech
$$
 I_l(s)=\int_0^\infty e^{-w}\frac{w^l}{(s+w)^{l+1}}\,dw,\qquad
 \sum_{j=1}^{l+1}c_{lj}z^{j-1}=\prod_{a=0}^{l-1}\frac{\theta+z+a}{a+1}.
$$
Dla $l=0$ iloczyn wynosi 1. Wszystkie $c_{lj}\ge0$, poza wskazanym zakresem bierzemy 0, a $\sum_j c_{lj}\delta^{j-1}=1$. W szeregu dwumianowym dla $(1-y)^{-\theta-z}$ podstawiamy $y=w/(s+w)$. Porównanie współczynników po $z$ i całkowanie nieujemnych wyrazów daje
$$
 R_{j,\theta}=\sum_{l\ge0}c_{lj} I_l,\qquad
 \sum_{j\ge1}\delta^{j-1}R_{j,\theta}=\sum_{l\ge0} I_l=\frac1s.
 \tag{242.2}
$$
Druga równość wynika również przez sumę geometryczną pod całką. Nie używamy zbieżności asymptotycznego szeregu w $1/s$.

## 2. Dolne osłony z rekurencji wstecz

Całkowanie pochodnej $e^{-w}w^l/(s+w)^{l+1}$ po pomnożeniu przez $s$ daje po uporządkowaniu
$$
 (s+1)I_0-I_1=1,\qquad
 (2l+1+s)I_l-l I_{l-1}-(l+1)I_{l+1}=0\quad(l\ge1).
$$
Rzeczywiście po podzieleniu pochodnej przez $e^{-w}w^l/(s+w)^{l+1}$ dostajemy $-1+l/w-(l+1)/(s+w)$. Używamy $s/w=1/y-1$ oraz $s/(s+w)=1-y$.

Przyjmijmy $q_n=0,\ q_{n-1}=1$ i obliczmy
$$
 q_{l-1}=\frac{(s+2l+1)q_l-(l+1)q_{l+1}}{l}\quad(l=n-1,\ldots,1),
 \qquad D_n=(s+1)q_0-q_1.
$$
Mamy $q_0>q_1>\dots>q_n$ dla $s>0$, bo $l(q_{l-1}-q_l)=s q_l+(l+1)(q_l-q_{l+1})$. To także dowodzi nieujemności współczynników $q_l$ i różnic. Zapiszmy $\ell_l=L_l(-s)$. Ze wzoru dwumianowego $\ell_0=1$, $\ell_1=1+s$ i $(l+1)\ell_{l+1}=(s+2l+1)\ell_l-l\ell_{l-1}$. Stąd
$$
 D_n=(l+1)(\ell_{l+1}q_l-\ell_l q_{l+1})=n\ell_n\quad(0\le l<n).
$$
Pierwsze wyrażenie po prawej nie zależy od $l$ przez obie rekurencje. Bierzemy $\underline I_l=q_l/D_n$ dla $l<n$, a dla $l\ge n$ bierzemy 0. Różnica $I_l-\underline I_l$ spełnia rekurencję jednorodną z początkowym stosunkiem $1+s$ do indeksu $n$ włącznie, więc
$$
 I_l-\underline I_l=\frac{\ell_l}{\ell_n}I_n>0\quad(0\le l\le n).
$$
Po zsumowaniu równań dla $q_l$ dostajemy $D_n=s\sum_{l=0}^{n-1}q_l+n$. Wobec tego
$$
 r_{j,n}=\sum_{l=0}^{n-1} c_{lj}\frac{q_l}{D_n},\qquad
 \frac1s-\sum_{l=0}^{n-1}\underline I_l=\frac{n}{sD_n}.
$$
Z (242.2) wynika (242.1). Dla każdego $j$ jest dodatni wkład co najmniej przy $l=j-1$, także dla $\theta=0$. Dolne granice rosną przy zwiększaniu $n$ przez $I_{n+1}<I_n$ i $\ell_{n+1}>\ell_n$.

## 3. Zbieżność na całej półosi i koszt współdzielonego błędu

Dla $A>0$ i każdego ustalonego $K\ge0$ zachodzi
$$
 \sup_{s\ge A}(1+s)^K E_n(s)\longrightarrow0.
$$
Wystarczy użyć wyrazu $\binom na s^a/a!$ w $\ell_n$ ze stałym całkowitym $a>K$. Dla $1\le j\le M$ można podstawiać
$$
 R_{j,\theta}=r_{j,n}+\delta^{1-j}E_n u_j,\qquad
 u_j>0,\qquad u_1+\cdots+u_M<1. \tag{242.3}
$$
Ostatnia nierówność jest ostra przez pozostałe wyrazy nieskończonej sumy. W szczególności błąd kombinacji liniowej $\sum_{j\le M}a_j R_{j,\theta}$ względem dolnych przybliżeń poszczególnych momentów mieści się między iloczynami $E_n$ przez najmniejszą i największą liczbę z listy $0,\delta^{1-j}a_j$. Nie trzeba dodawać osobnych modułów.

Przykładowo przy $\theta=0$, $n=2$ mamy $D_2=s^2+4s+2$, $r_{1,2}=(s+3)/D_2$, $r_{2,2}=1/D_2$, $E_2=2/(sD_2)$. Przy $s=1$ są to $4/7,1/7,2/7$. W zastosowaniu do pierwszego momentu samodzielna górna osłona z (241.1) może być ostrzejsza. Zaletą (242.1) jest kontrola wszystkich poziomów jednocześnie.

## 4. Inne potęgi i wagi

Dla $Jb(s)=\int_s^\infty b(u)\,du/u$, $\rho\ne0$, mamy
$$
 \rho J(e^{-s}s^\rho)=J(e^{-s}s^{\rho+1})-e^{-s}s^\rho .
$$
Dodatnie przesunięcia redukujemy tym samym równaniem, rozwiązując je względem $J(e^{-s}s^{\rho+1})$, co działa również przy $\rho=0$. Każdy wymierny wykładnik sprowadzamy do $\theta\in[0,1)$ i całkowitego przesunięcia. Powtórzenie całkowania daje sumę elementarnych jednomianów i składników $e^{-s}s^\theta R_{j,\theta}$. Przy $s=a e^{b_0 t}$ każda całka w czasie wprowadza jeszcze $1/b_0$. Każdą wagę traktujemy oddzielnie. Przy zapisie $C\exp(\nu b_0 t-ae^{b_0t})$ należy zachować czynnik $a^{-\nu}$.

Dla $k=1/d$ z $d$ naturalnym podstawiamy $y=t^{1/d}$. W $m$-tej całce dla $m\ge1$ dostajemy po przesunięciu $y\mapsto y+w$ wagę
$$
 \frac{d}{(m-1)!}(y+w)^{d-1}\big((y+w)^d-y^d\big)^{m-1}.
$$
Jest wielomianem po $w$ do stopnia $dm-1$. Każda potęga $w^q$ daje $q!$ razy całkę rzędu $q+1$ po zmiennej $y$, więc wciąż wystarcza (242.1). W szczególności brzegowe momenty całkowitego rzędu $m$ wymagają wtedy jedynie całki rzędu $dm$ po $y$ z odpowiednim czynnikiem. To redukcja wartości i błędów. [Program](certify_alfa_ccxliii.py) implementuje przypadek $k=1$ z jedną wagą i potęgami całkowitymi.

**Granica.** Zbieżność bez znanej dodatniej odległości od zera nie rozstrzyga dokładnej równości. [CCXLIII](ALFA_CCXLIII.md) rozpoznaje zera wynikające z algebraicznego czynnika oraz opisuje, gdzie znika gwarancja zakończenia.
