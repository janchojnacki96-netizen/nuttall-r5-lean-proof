# Alfa CCXIII · rosnący koszt i zmiana pierwszego wyrazu

17 grudnia 2026 · [B2–B4 i B8](PLAN_ABC_PO_CXCVIII.md) · [Dwie skale](ALFA_CCXI.md) · [Osłony](ALFA_CCXII.md) · [Test](check_alfa_ccxiii.py)

## 1. Kiedy można odrzucić całą warstwę

W ograniczonej skali CCXI, jeśli dla stałego $\eta>0$ każda usunięta grupa spełnia
$$
 \Psi(\ell_i)-D_i/(2rb)\le-\eta ,
$$
to przy wejściach CLVII otrzymujemy mocniejsze
$$
 E_r=\max(M_d,J)+O(W/T).\tag{213.1}
$$
Na poziomach $q\ge q_J-O(1+r^{1-\delta}/T)$ i $p\le r+1$ z CLVI strata wobec $s=b$ w (156.2) i na pionach CLXIII wynosi $o(b)$ dla ograniczonych parametrów pionu. Dla małych $\ell_i$ stosujemy jeden stały pion dla $\epsilon$ jak w CCXII §2. W pozostałych (212.2) i optymalizacja z CLXIII dają po odjęciu kosztu zapas $\gtrsim rb$, także po rozdrobnieniu. Wagi mają $A_i\ge r^{1-o(1)}$, zatem do przywrócenia skoku działa CLVII, a pozostałe karty nie zmieniają się. Dostajemy (157.1) i pod jego dodatkowymi założeniami również (142.1). Równość w zerze skali w (211.1) bez stałego zapasu nie daje tego wniosku.

## 2. Przesunięcie wspólnej ceny

W rosnącej skali $c/b\to\infty$, $c\to0$, $\ell_i=Z_i/c^2$, $U=\log(\sqrt2/c)$ wybieramy dla danego rzędu liczbę $D_0\ge0$, która ogranicza od dołu koszty wszystkich usuwanych grup z $\ell_i>0$. Oznaczamy
$$
 \xi=1-\frac{kT D_0}{2r},\qquad
 L'_r=\frac{\xi r}{kTU},\qquad
 A'_r=\min_{\ell_i>0}\left(\frac{D_i-D_0}{L'_r}-\log\ell_i\right).
$$
Zakładamy $\xi\ge\xi_0>0$ i $A'_r=O(1)$. Przy wejściach analitycznych CCXII projekt daje
$$
 E_r=\max\left(M_d,J,\frac{\xi}{U+A'_r/2}\right)+o(U^{-2}).\tag{213.2}
$$
Przy $D_0=0$ odzyskujemy drugą linię (212.1), gdyż $J^{-1}-U\to\infty$. W szczególności gdy tylko jedna grupa ma $Z_i>0$ w usuniętej części, bierzemy $D_0=D_i$, $A'_r=0$. Dopuszcza to $D_i/L_r\to\infty$ nawet z $D_i$ rzędu $r/T$.

**Rachunek wysokości.** Na nowej karcie wybieramy
$$
 q=r+\frac{r\xi}{kT(U+h)},\qquad p=r,\qquad
 s=1-r/q,\quad \tau=s/c,\quad N=qc .
$$
Przed zaokrągleniem $qs=q-r$, więc dokładnie
$$
 \frac{2q/(kT)-D_0}{qs}=2(U+h)+\frac{2}{kT} .\tag{213.3}
$$
W (172.2) zastąpienie $\varepsilon$ przez $1/(kT)$ w tym rachunku kosztuje $O(U(W/T+c^2))=o(1)$ przy ograniczonym $z$, przez (36.1). Przy $D=T c^{2k}$ nadal $\tau\to0$, $D\tau\to\infty$, $\varepsilon/\tau=O(cU)$, jednostajnie po $\xi$. Po odjęciu $D_0$ od **całego** wykładnika przed podzieleniem przez $qs$ dostajemy więc na pionie $v=\tau A+it$
$$
 (\Re(NF)-D_0)/(qs)=2h+\log2-2\log|t|-2A/t^2+AX+o(1).
$$
Zachowujemy dwie pochodne po parametrach na kartach CXC, bo $\xi$ jest stałe przy różniczkowaniu po $h,\ell,z$, (213.3) jest dokładne, a pochodne $\tau$ po $h$ są $O(\tau)$. Równania siodła nie zawierają stałej $D_0$. Ponieważ $qs/L'_r\to1$, po odjęciu reszty ceny dostajemy w skali $L'_r$ wysokość
$$
 2h+\log(\ell-z)-(D_i-D_0)/L'_r+o(1)
$$
dla ograniczonej ceny resztowej. Przy dolnej osłonie normalizację (191.1) liczymy z pełnym $D'_*$ części zwycięskiej.

**Góra.** Wybieramy $q$ z poprawką w jednostkach $E$ równą maksimum $M_d+U^{-3},J+U^{-3},\xi/(U+A'_r/2-\eta)$ dla małego stałego $\eta>0$. Dla grup bierzemy pion trzeciej wartości. Przy większym $q$ i $p\le r$ porównujemy wyrażenie przed odjęciem kosztu po podzieleniu przez $q$, jak w CLXXII §3. W członie $D_0/q$ zmiana wobec poziomu porównawczego kosztuje $O(T^{-2})=o(1/(TU))$, bo $D_0=O(r/T)$ i $q-r=O(r/T)$. Resztę ceny odejmujemy w aktualnej normalizacji, z dopuszczalnym błędem $o(1)$ w skali $L'_r$ przy ograniczonej cenie resztowej. Dla większych wystarcza obciąć ją od góry do dużej stałej w tych jednostkach. Po rozdrobnieniu dolna granica ceny $D_0$ może zmaleć o $r^{o(1)}$ przez (91.3), co niczego nie zmienia. Przy $\ell_i=0$ i $A_i\ge r$ wystarczy zanik pierwotny. W §4 CCXII na prawym łączniku przy dużym iloczynie potrzebujemy teraz pochłonąć również $D_0$. Istotnie $r\tau\gg r/T$ w sensie ilorazu dążącego do nieskończoności, ponieważ $cU\to0$ i $\xi\ge\xi_0$. Pozostałe straty działają **po** odjęciu ceny. Zatrzymane karty i skok mają zapas.

**Dół.** Wybieramy podciągi z granicami rozszerzonymi różnic trzech progów w jednostkach $U^{-2}$ oraz z granicą zbiorów par jak w CCXI. Jeśli $M_d$ osiąga maksimum z dokładnością $o(U^{-2})$, działa (171.1). W przeciwnym razie ma stały ubytek w tych jednostkach. Piszmy $Q_g=\xi/(U+A'_r/2)$.

- Jeśli $J-Q_g\ge\eta/U^2$, w szczególności $W\asymp U$, bierzemy poziom $J-\gamma/W^2$ z małym stałym $\gamma>0$. Pozostaje on wyżej niż $\xi/(U+A'_r/2-\gamma')$ dla dostatecznie małego $\gamma'>0$. Zatem porównanie pionów z górnej osłony usuwa grupy z zapasem. Stosujemy CLXV §3 i CXCII §2 do skoku przy $\theta$ rzędu $b^2$, a następnie $\gamma\downarrow0$.
- Jeśli $Q_g\ge J-o(U^{-2})$, używamy CCXI §3 dla cen resztowych. Wybieramy mały stały $z_0>0$ z jednoznacznym maksimum, potem krótki przedział $h$ jak w CCXII. Zmiana progu wobec $Q_g$ jest dowolnie mała w jednostkach $U^{-2}$. Przy $q$ poniżej $q_J$ mamy wtedy $U\asymp W$ i $s/b=1+O(1/W)$. W czasach $\theta=z c^2$ bliskich wybranemu mamy $\theta/b^2\to\infty$. Skok albo znika przez koniec odcinka cięcia, albo jest wykładniczo mały. Istotnie na dużej półosi, przy $w=v/b$, z (36.3) jak w CLXV §3, po podzieleniu przez $b$ mamy górną osłonę
$$
 C-2(s/b)\log v-1/v-(\theta/b^2)v .
$$
Tutaj $\varepsilon-e(q)=O(\theta/T)$ w razie obecnego skoku z $\theta=O(T^{-2})$. Maksimum osłony dąży do $-\infty$ przez rozdzielenie $v\le1$ i $v\ge1$, zachowujemy połowę liniowego spadku. Na zwartym początku działa XXXVIII. Gdy $q\ge q_J$, można porównać z poziomem $q_J$ przez monotoniczność przy dużym $w$ jak w CLVII. Wniosek obejmuje remis ze skokiem. Pozostaje jedna karta CCXII §4, teraz z ceną resztową w równaniu progu i pełnym kosztem przy odzyskaniu amplitudy. Ma oba znaki przy tym samym $p,q$. To kończy argument (213.2).

## 3. Przykład rozróżniający skale i granice wyniku

Weźmy $T_{n+1}=T_n^3$, $T_1$ duże, $r_n=\lfloor e^{T_n}\rfloor$, $c_n=T_n^{-1/2}$, $u_n=T_n(1-c_n^{2k})$ i do pierwszej wagi dodajmy składniki
$$
 d_n e^{-\exp(u_n)Y},\qquad
 d_n=\exp(-2\gamma e^{T_n}/(kT_n)),\qquad 0<\gamma<1 .
$$
Grupy są pojedyncze i spełniają (91.5). Wzdłuż $r_n$ jedyną usuwaną grupą z $Z_i>0$ jest bieżąca, $c/c_n\to1$, $U\sim W/2$, $\xi\to1-\gamma$, $D_n/L_r\sim2\gamma U\to\infty$. Poprzednie grupy dają co najwyżej $O(T_n^{-2/3})$ przez (77.3), bo $k\ge k_c$. Zatem projekt (213.2) daje
$$
 W E_{r_n}\longrightarrow\max(1,2(1-\gamma)).
$$
Przy $\gamma=1/4$ grupa wciąż wygrywa, przy $\gamma=3/4$ wygrywa skok. Iloraz $D_i/L_r\to\infty$ sam nie pozwala usuwać grup na rosnącej skali. Dla porównania w [CXCII §3](ALFA_CXCII.md) na tamtym ciągu dodatni profil pierwszej pary pozostaje przypadkiem A, a drugą usuwa (152.1) po uwzględnieniu jej kosztu.

**Nieobjęte przypadki.** Przy $D_i\ge(2/k+\eta)r/T$ dla całej części z $dT<u_i<T$ i $c\to0$ działa (152.1) z CLVII. W (213.2) pozostaje m.in. strefa $\xi\to0$ poza zasięgiem (152.1) oraz grupy tak różnie położone, że przy pożądanym $D_0$ nie da się ograniczyć $A'_r$. Nie zakładamy też automatycznie $c\to0$ przy $M\to0$.

**Dokładność.** Przy drugiej poprawce $o(V^{-2})$, $V=W$ lub $U$, po przeliczeniu na minimum mamy błąd $o(r/(TV^2))$. W (213.1) mamy zamiast tego $O(rW/T^2)$. Żaden z zapisów sam nie wyznacza efektywnego przedziału całkowitego przy konkretnym $r$. W skończonych sumach CLXXX niezależnym sposobem wyznaczenia przedziału jest [CCIX](ALFA_CCIX.md).
