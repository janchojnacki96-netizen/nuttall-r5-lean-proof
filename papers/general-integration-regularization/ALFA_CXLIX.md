# Alfa CXLIX · dwa przesunięcia usuwają rezonans pary

17 grudnia 2026 · A · [Liczba maksimów](ALFA_CXLVIII.md) · [Przesunięcia](ALFA_CXXV.md)

Po zaokrągleniu z CXXV wolno dodać tę samą ograniczoną liczbę całkowitą $n\ge0$ do $p'$ i $q'$. Zapas z CXXI §2 to umożliwia. W (125.2) dowód przez rozwinięcie Taylora działa dla dowolnych ustalonych ograniczeń przyrostów. Moduł w (125.3) się nie zmienia. Na karcie $w=2i\cosh v$ dodatkowy kąt wraz z przesunięciem czasu o $Y/q$ to
$$
 n\kappa(s)-2Ys/h,\qquad s=\sinh v,\quad
 i\kappa(s)=A_0(w)-wA_0'(w).\tag{149.1}
$$
Na wspólnej gałęzi od góry $A_0'=\tanh v-1$, więc prawa strona jest urojona, a $\kappa'(s)=-2/(1+s^2)$. Stała całkowania nie jest potrzebna.

**Teza.** Dla prawie każdego małego czasu z dwoma maksymalizatorami z CXLVIII nie istnieje $(j_1,j_2)\in\mathbb Z^2\setminus\{0\}$ z
$$
 j_1s_1+j_2s_2=0,\qquad j_1\kappa(s_1)+j_2\kappa(s_2)\in2\pi\mathbb Z .\tag{149.2}
$$
Istotnie $s_2=a s_1$ z dodatnim wymiernym $a\ne1$, a $\kappa(as)-a\kappa(s)$ jest ściśle monotoniczna przez wzór na pochodną. Takich par $(v_1,v_2)$ jest najwyżej przeliczalnie wiele.

Wykluczymy każdą ustaloną parę poza zbiorem miary zero. Oznaczmy
$$
 L_j(h)=\frac{l_j^2}{v_j}\left[l_j(\alpha_j-P(1-hy_j)^d)-y_j\right],
 \qquad m_j=\frac{l_j^2 y_j}{v_j}.
$$
Liczby $m_j$ są różne przez ścisły wzrost $\sinh(2v)/(2v)$. Z (148.1) wynika
$$
 h C(1-h)=F(h)=\frac{L_1(h)-L_2(h)}{m_1-m_2}.
$$
W każdym nieizolowanym punkcie tego zbioru, w którym istnieje pochodna obwiedni, można różniczkować równość wzdłuż ciągu z tego zbioru. Otrzymujemy
$$
 F-hF'=L_1-m_1F .
$$
Gdyby zbiór miał dodatnią miarę, ostatnia równość funkcji analitycznych zachodziłaby na $(0,1/\max y_j)$. Na prawym końcu $F'$ jest nieograniczona przez dokładnie jeden składnik z wykładnikiem $d-1<0$, a $F,L_1$ pozostają ograniczone. To sprzeczność. Argument dopuszcza zmienne położenia $x_j$ i koszty.

## Jednostajny wybór kątów

Przy braku (149.2) dla dowolnej dokładności $\rho\in(0,\pi)$ istnieją skończone $N,A$ pozwalające trafić z dowolnych początkowych faz w dowolne dwie fazy z błędem $<\rho$ przy $0\le n<N$, $|Y|\le A$. Dla błędów faz $\phi_j$ uśredniamy
$$
 \prod_{j=1}^2 ((1+\cos\phi_j)/2)^b
$$
po tych parametrach. Dla całkowitego $b$ suma Fouriera jest skończona. Każdy niezerowy tryb zanika w granicy średnich przez całkę wykładniczą albo sumę geometryczną, jednostajnie w fazach początkowych. Stała jest co najmniej $(2b+1)^{-2}$ przez środkowy współczynnik dwumianowy. Poza celem iloczyn jest najwyżej $\cos^{2b}(\rho/2)$. Wybieramy najpierw duże $b$, potem $N,A$. Dla jednej fazy wystarcza sam czas. W [CLI](ALFA_CLI.md) używamy wyłącznie celu z obiema fazami równymi $\pi$.
