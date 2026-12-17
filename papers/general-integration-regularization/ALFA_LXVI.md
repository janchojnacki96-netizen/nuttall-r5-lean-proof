# Alfa LXVI · kolejna poprawka i wolna zbieżność dla nieparzystych potęg

17 grudnia 2026 · [Punkt 1](STATUS.md#kolejnosc) · [Próg](ALFA_LXV.md) · [Test porównawczy](check_alfa_lxiii_lxv.py)

**Uściślenie projektu (63.2).** Przy oznaczeniach i założeniach [LXIII](ALFA_LXIII.md)–[LXV](ALFA_LXV.md), $D=\log r$, $B_r=\log D$, proponowany wzór jawny ma postać
$$
 m_f(r)=r-\frac{r}{kD}+
 \frac{H_k\,r}{2kD\big(B_r+\log B_r+1+
                 \log(8k\cos^2(\phi/2)/H_k)+o(1)\big)} .
\tag{66.1}
$$
Korzystamy tu dodatkowo z całki w [LIX §4](ALFA_LIX.md). Dla $k=2$ otrzymujemy (59.3). Dokładność (65.3) jest większa, lecz wymaga rozwiązania równania z pełnym potencjałem.

## 1. Wyraz proporcjonalny do h

Wzdłuż $w=2e^{i\psi}$, $0\le\psi\le\pi/3$, z dokładnością $o(h)$ zamiast $o(\varepsilon)$ w (64.1) mamy
$$
 wP'(w)=2+2\varepsilon w\log(1+2/w)-\frac{2h w}{2+w}+o(h).
$$
Istotnie w (45.4) dla $s=w/R$ mamy
$2(\sqrt{1+2ds+s^2}-s-d)=2h/(1+s)+o(h)$
przez $1-d=h+O(\varepsilon^2B)$ oraz $R=2+O(\varepsilon B)$. Dodatkowe $-2h$ pochodzi od $2(\lambda-1)$. Pozostałe zmiany kosztują $O(\varepsilon^2 B)=o(h)$, a cięcie jest w stałej odległości. Stąd dla $w=2e^{i\psi}$ oraz dla $w=W(-r_*e^{-i\psi})$ w otoczeniu $\phi$
$$
 \Re(iwP'(w))=\varepsilon J'(\psi)+h\tan(\psi/2)+o(h).
\tag{66.2}
$$
W drugim zastosowaniu $w=2e^{i\psi}+O(\varepsilon)$, a pochodna prawej strony rozwinięcia $wP'$ względem $w$ ma rząd $O(\varepsilon)$, więc zmiana jest $o(h)$.

Na osi dodatniej z rachunku $E_0(2)$ w LIX §4 mamy
$$
 D(2)-2r_0+2\varepsilon=\varepsilon J(0)-h(1+\log(8/h))+o(h),
$$
gdzie $D(w)$ oznacza funkcję z LVI. Rachunek jest ten sam dla ustalonego $k$, gdyż w (45.4) wszystkie wyrazy zależne od wyższych współczynników $H_L$ trafiły już do reszty $o(h)$, a $1/L=O_k(\varepsilon)$. Całkujemy (66.2) od zera do $\phi$. Dodajemy $\Re(w_c x_*)$ i $-\varepsilon\Re e^{z_*}$ jak w (64.3). Przejście od $w_c$ do $w_*$ kosztuje $O(\varepsilon^2)$. Dostajemy przy $\theta=O(\varepsilon)$
$$
 \Re F_*=\varepsilon H_k-2(1+\cos\phi)\theta
      -h\big(1+\log(8\cos^2(\phi/2)/h)\big)+o(h).
\tag{66.3}
$$
Znak poprawki sprawdza też pochodna jawnego członu po $\lambda$ przy stałym $\varepsilon$ zgodna z (65.4). Nie różniczkujemy reszty.

W (65.2) mamy $\Re F_*=O((\log q)/q)=o(h)$. Dla $y=H_k\varepsilon/h$ dostajemy $y=B+\log y+1+\log(8\cos^2(\phi/2)/H_k)+o(1)$. Mamy $y\sim B$, $B=B_r+\log k+o(1)$ i $2q_0=r/(1+\varepsilon-h/2)$. Koszt zastąpienia $\varepsilon$ przez $1/(kD)$ wynosi $O(r B_r/D^2)=o(r/(D B_r^2))$ w liczbie całkowań. Z (65.3) błąd zaokrąglenia to $O(1)$. To daje (66.1).

## 2. Kontrola przez różnicę wartości w sąsiednich siodłach

Dla $\theta=O(\varepsilon^2)$ oraz ustalonego całkowitego $n$ weźmy rozwiązanie przy $z_n=\log2+i(2n+1)\pi+O(\varepsilon)$ i niech $u_n=-(2n+1)\pi$. Wtedy
$$
 \frac{\Re(F(z_0)-F(z_n))}{\varepsilon^2}
 = \left[J'(\phi)+\frac h\varepsilon\tan(\phi/2)\right](u_0-u_n)
          - k(u_0^2-u_n^2)+o(h/\varepsilon).
\tag{66.4}
$$
Tutaj $z_0=z_*$ z LXIV, nie siodło potencjału z XXXI. Zapiszmy $x(z_n)=-r_n e^{-i\psi_n}$. Z dwumianu dla $Y(z)$ mamy
$$
 \psi_n=\phi+\varepsilon u_n+O(\varepsilon^2),\qquad
 r_n-r_*=\varepsilon\Re(z_n-z_*)+
    \tfrac{k}{2}\varepsilon^2(u_n^2-u_0^2)+O(\varepsilon^3).
$$
Istotnie składnik poprzeczny modułu daje $1/2$, a rzeczywista część wyrazu kwadratowego z pierwiastka daje $(k-1)/2$. Pochodna radialna $\Re D_0(x)$ przy tych promieniach to $-2+O(\varepsilon)$. Jej wkład $-2\varepsilon\Re(z_n-z_*)$ kasuje się z różnicą $-\varepsilon\Re(e^{z_n}-e^{z_*})$ do $O(\varepsilon^3)$, po rozwinięciu wokół dwóch punktów o wykładniku równym $-2$. Pozostaje (66.2) na odcinku kątowym i wskazana różnica kwadratów. To porównanie wartości siodłowych nie wymaga deformacji do każdego z przegrywających siodeł.

**Diagnostyka.** W [modelu (30.1)](check_alfa_lxiii_lxv.py) z dokładną zmianą $x(z)$, przy $k=3$, $h=H_k\varepsilon/B$, $\theta=\varepsilon^2$ porównano trzy różnice dla $n=-2,-1,1$. Tabela podaje największy błąd bezwzględny po podzieleniu różnicy akcji przez $\varepsilon^2$.

| $B$ | Bez wyrazu z tangensem | Z wyrazem z (66.4) |
|---:|---:|---:|
| 14 | 2,64915 | 0,00119 |
| 28 | 1,32398 | $9,75\cdot10^{-10}$ |
| 56 | 0,66199 | $6,70\cdot10^{-22}$ |

To kontrola rachunku dla modelu przy bardzo małym parametrze. Nie jest to pomiar błędu (66.1) dla rzeczywistych minimów. W szczególności liczby $B$ w tabeli nie są rzędami $r$.
