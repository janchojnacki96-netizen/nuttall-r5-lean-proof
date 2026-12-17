# Alfa CXLI · zejście o jedno całkowanie przez test w zerze

17 grudnia 2026 · C i D · [Słaby znak](ALFA_LXVII.md) · [Próg](ALFA_CXLII.md) · [Test](check_alfa_cxli.py)

**Lemat dokładny.** Piszemy $g_m=I^mf$, $g_{m+1}'=-g_m$, $T_{p,m}=\epsilon_p W(g_m,g_m',\ldots,g_m^{(p-1)})$ z $\epsilon_p=(-1)^{p(p-1)/2}$ oraz $T_{0,m}=1$. Wystarczy odpowiednia różniczkowalność we wnętrzu. Dla $p\ge1$
$$
 T'_{p,m}T_{p,m+1}-T_{p,m}T'_{p,m+1}
   =T_{p-1,m}T_{p+1,m+1}.\tag{141.1}
$$
Nie ma wymogu niezerowości. Dla $p=1$ wynikiem jest $g'_m g_{m+1}+g_m^2$.

**Dowód.** Weźmy listę $A=(g_m,\ldots,g_m^{(p-2)})$ pustą dla $p=1$, $y=g_{m+1}$, $z=g_m^{(p-1)}$. Zastosujmy tożsamość Desnanota i Jacobiego do $W(A,y,z)$ z usunięciami ostatnich dwóch wierszy i kolumn. Pochodna wrońskianu zmienia tylko ostatni wiersz, inne dają powtórzenie. Stąd
$$
 W(A,z)'W(A,y)-W(A,z)W(A,y)'=W(A)W(A,y,z).
$$
Przeniesienie $y$ na początek i zastąpienie kolumn z $g_m$ przez pochodne $y$ daje w $W(A,y)$ znak dodatni, w $W(A,y,z)$ ujemny. Ponieważ $\epsilon_{p-1}\epsilon_{p+1}=-1$, dostajemy (141.1).

**Test lokalny.** Przy $T_{p,m+1}>0$ mamy
$$
 \left(\frac{T_{p,m}}{T_{p,m+1}}\right)'=
 \frac{T_{p-1,m}T_{p+1,m+1}}{T_{p,m+1}^2}.\tag{141.2}
$$
Jeśli mianownik jest dodatni także w zerze, $T_{p,m}$ ciągły do zera, a licznik po prawej dodatni we wnętrzu, $T_{p,m}(0)\ge0$ wystarcza do ścisłej dodatniości dla wszystkich $t>0$. Wystarcza nawet nieujemność licznika bez przedziału zerowego. Przy równoczesnym zerze obu wyznaczników w ilorazie nie wolno stosować tego testu bez kontroli granicy ilorazu.

**Wniosek dla skończonego rzędu.** Przy hipotezach (67.1) dla obu poziomów, $SR_{r+1}(g_{m+1})$ oraz $T_{p,m+1}(0)>0$ dla $1\le p\le r$, przy ciągłości badanych wyznaczników do zera, mamy
$$
 SR_r(g_m)\quad\Longleftrightarrow\quad
 T_{p,m}(0)\ge0\quad(1\le p\le r).\tag{141.3}
$$
Konieczność wynika ze zlewania węzłów i ciągłości. Dla wystarczalności stosujemy (141.2) kolejno od $p=1$. Poprzedni rozmiar daje już ścisły znak. Dla $p=r$ ostatni wyznacznik wyższego poziomu ma słaby znak i nie znika na przedziale przez analityczność. Wszystkie ilorazy rosną ściśle. Kończymy przez (67.1).

Jest to krok w dół kosztem jednego rozmiaru. Samo $SR_r(g_{m+1})$ nie dostarcza znaku $T_{r+1,m+1}$. Nie można więc automatycznie powtarzać procedury od dowolnego znanego górnego oszacowania.
