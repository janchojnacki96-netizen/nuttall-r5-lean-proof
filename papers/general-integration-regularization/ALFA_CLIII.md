# Alfa CLIII · zejście bez zwiększania rzędu

17 grudnia 2026 · C · [Tożsamość](ALFA_CXLI.md) · [Kryterium](ALFA_LXVII.md) · [Przejście](ALFA_CXIV.md)

**Twierdzenie dokładne.** Zakładamy (67.1) na obu poziomach, $SR_r(g_{m+1})$ i ustalony ścisły znak $T_{r,m}$ w pewnym prawym otoczeniu zera oraz ścisły dodatni znak na dalekim ogonie dla wszystkich używanych rozmiarów, w tym $r+1$ na wyższym poziomie. Niech $A_p=T_{p,m}$, $B_p=T_{p,m+1}$. Przez dodatni znak przy zerze rozumiemy dodatniość na pewnym $(0,\epsilon)$. Wtedy $SR_r(g_m)$ zachodzi dokładnie przy łącznym spełnieniu warunków

1. Wszystkie $A_p$, $1\le p\le r$, mają dodatni znak przy zerze.
2. $B_r$ nie ma zera we wnętrzu półosi.
3. W każdym dodatnim punkcie zmiany znaku $B_{r+1}$ z minusa na plus mamy $A_r\ge0$.

**Dowód.** Dla $p<r$ mamy $B_p>0$, $B_{p+1}\ge0$ we wnętrzu. Indukcyjnie (141.2) daje ścisły wzrost $A_p/B_p$, bo $A_{p-1}>0$ i analityczny czynnik $B_{p+1}$ nie znika na przedziale. Wystarcza dodatni znak przy zerze. Konieczność warunku 1 dla $p=r$ wymaga wykluczenia ciągu zer przy brzegu. Wyklucza go przyjęte założenie o znaku, automatyczne w klasie poniżej. Bez tej dodatkowej regularności w punkcie 1 dla $p=r$ należy wymagać tylko nieujemności na takim przedziale.

Warunek 2 jest konieczny. Gdy $B_r(t_0)=0$ dla $t_0>0$, jego rząd $d$ jest parzysty i dodatni. Z tożsamości Tody $B_{r-1}B_{r+1}=(B_r')^2-B_r B_r''$ i (141.2) na prawo od $t_0$ mamy
$$
 (A_r/B_r)'=-\frac{A_{r-1}}{B_{r-1}}(\log B_r)''
 =\frac{d A_{r-1}(t_0)}{B_{r-1}(t_0)(t-t_0)^2}+O((t-t_0)^{-1}).
$$
Całkując od stałego punktu po prawej wstecz dostajemy $A_r/B_r\to-\infty$. To wyklucza zejście, nawet gdy $A_r(t_0)=0$.

Jeśli $B_r>0$, pochodna $A_r/B_r$ ma znak $B_{r+1}$. Przy nieujemności blisko zera i dodatniości daleko na ogonie ewentualne ujemne minimum ilorazu leży we wnętrzu. Przez analityczność i brak stałego odcinka jest tam zmiana pochodnej z minusa na plus. To dowodzi równoważności przez (67.1).

## Jak sprawdzić brzeg

W klasie $f(t)=F(t^k)$ z $F$ analityczną w zerze, $k>0$, $m\ge1$, mamy dla małych $t>0$
$$
 g_m(t)=\sum_{j=0}^{m-1}(-1)^j a_{m-j}t^j/j!
 +(-1)^m\sum_{n\ge0}[z^n]F(z)
 \frac{\Gamma(1+nk)}{\Gamma(1+nk+m)}t^{nk+m}.
$$
Tu $a_j$ są momentami z CXLII. Wzór wynika z $g_m^{(m)}=(-1)^m f$ i całkowania szeregu z zerowymi danymi początkowymi dla drugiej sumy. Po skończenie wielu pochodnych i iloczynach szeregi zbiegają bezwzględnie dla małych dodatnich $t$, a poniżej każdej granicy występuje skończenie wiele wykładników. Po złączeniu równych potęg istnieje pierwszy niezerowy współczynnik przez analityczność we wnętrzu i znak na ogonie. Dotyczy to również $B_r,B_{r+1}$. Zatem test obejmuje skończoną liczbę punktów dla każdego ustalonego rzędu. Nie daje jednostajnej liczby operacji ani procedury wykrywania równości z przybliżeń.

Przy $B_p(0)>0$, ciągłości $A_p$ do brzegu i $p<r$ wystarcza $A_p(0)\ge0$ przez ścisły wzrost ilorazu. Przy wspólnym zerze stosujemy rozwinięcie.

## Zastosowanie w (50.1)

Przy założeniach CXIV przechodzimy w dół od znanego górnego poziomu w oknie do pierwszej porażki lub dolnego ograniczenia. Dziedziczenie znaku uzasadnia przerwanie. Na każdym kroku dla $p<r$ wystarczają badania przy zerze z góry tej notatki. Dla $p=r$ można zastąpić całą część testu dotyczącą tego rozmiaru przez wiersz $p=r$ w (114.1). Wtedy nie trzeba wyznaczać zer $B_r,B_{r+1}$. Równoważność wynika z dowodu CXIV dla pojedynczego rozmiaru. Dla $p<r-L_0$ pozostaje tamten automatyczny znak. Tak więc poszukiwanie punktów wewnętrznych na każdym poziomie ograniczamy do **jednego rozmiaru**. Obowiązuje zależność od (113.1) i od nieefektywnego początku okna.
