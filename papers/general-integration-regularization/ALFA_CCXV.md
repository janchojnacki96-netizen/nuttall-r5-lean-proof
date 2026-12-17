# Alfa CCXV · ogon wag potęgowych jako całka po zespolonych położeniach

17 grudnia 2026 · [A6](PLAN_ABC_PO_CXCVIII.md) · [Punkt wyjścia](ALFA_CCXIV.md) · [Zastosowanie](ALFA_CCXVI.md)

Przy $0<\delta<1$ i $Y=e^{t^k}$ badamy $\sum_{j\ge1}e^{-j^\delta Y}$. Odcinamy ogon między indeksami. Niech $J=n+1/2$, $n\ge1$ całkowite, $Z=J^\delta Y$, $P=\pi/2$ i
$$
 H_J(Z)=\sum_{j>n}\exp(-Z(j/J)^\delta),\quad
 d(v)=1/(1+e^{2\pi v}),\qquad f_\pm(v)=\exp[-Z(1\pm iv/J)^\delta].
$$
Poniższy lemat jest niezależny od wyznaczników. W zastosowaniu $J\sim q$, $T=\log q$, $R=q/T$. Stałe mogą zależeć od ustalonego $\delta$.

## 1. Dwie zgodne reprezentacje

Przy $\Re Z>0$ mamy
$$
 H_J(Z)=J\int_1^\infty e^{-Z u^\delta}\,du
       -i\int_0^\infty d(v)(f_+(v)-f_-(v))\,dv. \tag{215.1}
$$
Dla dodatniego $Z$ stosujemy [wzór Abela–Plany, DLMF 2.10.2](https://dlmf.nist.gov/2.10.E2) do sum o krokach $1/2$ i $1$ od $J$ z połówką lewego końca. Na prawym końcu wysyłamy granicę do nieskończoności. W prawej półpłaszczyźnie $\Re u^\delta\ge\cos(\delta\pi/2)|u|^\delta$, więc pochodne na prawym boku znikają jednostajnie, co wystarcza już przy jednym wyrazie reszty DLMF. Po odjęciu zostają półkroki o nieparzystym liczniku. Po zmianie skali jądro wynosi $2/(e^{4\pi v}-1)-1/(e^{2\pi v}-1)=-d(v)$. Dla zespolonego $Z$ korzystamy z analityczności. Całka poprawkowa jest całkowita w $Z$ przez $\delta<1$.

W pierwszej całce można też użyć
$$
 J\Gamma(1+1/\delta) Z^{-1/\delta}-J\int_0^1 e^{-Z u^\delta}\,du .\tag{215.2}
$$
Jest to przedłużenie na płaszczyznę logarytmu $Z$, z rzeczywistym początkiem gałęzi. Dla $|\arg Z-P|\le\eta$ przy dostatecznie małym stałym $\eta>0$ dostajemy wygodniejszą postać
$$
 H_J(Z)=-i\int_0^\infty \left[(1-d(v)) f_-(v)+d(v)f_+(v)\right]\,dv .\tag{215.3}
$$
Rzeczywiście dla $P-\eta<\arg Z<P$ obracamy promień od $1$ w dół o $\pi/2$. Na dużym łuku $\arg(Zu^\delta)$ pozostaje wewnątrz $(-\pi/2,\pi/2)$ ze stałym zapasem dla każdego takiego $Z$. Pierwsza całka w (215.1) daje $-i\int f_-$, a dalej przedłużamy analitycznie, biorąc np. $2\eta<\delta\pi/2$. Dolną drogę otrzymujemy przez sprzężenie całego wzoru.

## 2. Osłony z zachowaniem czynnika końcowego

Dla $|Z|\le C R$ z dowolnym stałym $C$ mamy
$$
 |d(v) f_+(v)|\le e^{-\Re Z-\pi v}.
$$
Istotnie $|(1+it)^\delta-1|\le\delta t$ przez całkowanie po pionie i $\delta |Z|/J\to0$. To samo działa z minusem. Dla dolnego promienia, po zmniejszeniu $\eta$,
$$
 \Re\{Z[(1-it)^\delta-1]\}\ge c|Z|\min(t,t^\delta),\qquad t\ge0 .
$$
Pochodna po $t$ ma po wyjęciu $\delta |Z|\,|1-it|^{\delta-1}$ postać $\cos(\arg Z-P+(1-\delta)\arctan t)$, oddzieloną od 0. Całkujemy. W konsekwencji dla $|\arg Z-P|\le\eta$,
$$
 |H_J(Z)|\le C_\delta e^{-\Re Z}
 \left[1+J\big(|Z|^{-1}+|Z|^{-1/\delta}\big)\right].\tag{215.4}
$$
Jest to także osłona całki z modułów **dwóch** składników (215.3). Przy $c_0R\le |Z|\le C R$ i ustalonym małym $\gamma>0$ część $v>\gamma J$ zyskuje czynnik $O(e^{-c_\gamma R})$ po zachowaniu połowy spadku. Przy $|Z|\ge C R$ i $\Re Z\ge c_0 |Z|$ stosujemy wprost szereg. Całka porównawcza po wyjęciu połowy zaniku daje $O((1+J)e^{-c_0 |Z|/2})$ dla $|Z|\ge1$.

Wreszcie przy $e^{-C_1T}\le|Z|\le \epsilon R$ i dowolnym ograniczonym rzeczywistym argumencie na wybranym przedłużeniu mamy przez (215.1)–(215.2)
$$
 |H_J(Z)|\le \exp\big(\epsilon R+O_{\delta,C_1}(T)\big).\tag{215.5}
$$
W pierwszym składniku (215.2) moduł potęgi jest dokładnie $|Z|^{-1/\delta}$. W drugim kosztem jest $e^{|Z|}$, a w poprawce stosujemy osłonę z początku paragrafu. Stałą $\epsilon$ wybieramy po ustaleniu zapasu na wysokiej drodze.

## 3. Zespolone położenia do odzyskiwania masy

Niech $s=\delta$, $J=\lfloor q\rfloor+1/2$, $x_J=\delta\log J/T$ i
$$
 x_\pm(v)=x_J+\frac{\delta}{T}\log(1\pm iv/J).
$$
Przy $v\le\gamma J$ są to punkty $|x_\pm-s|\le C_\gamma/T$. Dla testu holomorficznego $g$ definiujemy
$$
 \Lambda_J(g)=-i\int_0^{\gamma J}
 \left[(1-d(v))g(x_-(v))+d(v)g(x_+(v))\right]\,dv. \tag{215.6}
$$
Jego norma jest co najwyżej $\gamma J$. Na środkowym prostokącie (122.1) wagi $J^\delta$, przy $|Z|\asymp R$ i małym $|\arg Z-P|$, (215.3) jest więc z dokładnością z §2 działaniem (215.6) na $g(x)=\exp(-e^{Tx}Y)$. Tożsamość jest stosowana tylko tam, gdzie obowiązują osłony. W dalszej części drogi wracamy do (215.4), (215.5) lub pierwotnego szeregu. Zwykła suma modułów po wszystkich rzeczywistych $j$ na wysokości ponad $P$ byłaby rozbieżna.
