# Alfa CCXX · wybór fazy na poziomie całkowitym blisko połączenia siodeł

17 grudnia 2026 · [B4](PLAN_ABC_PO_CXCVIII.md) · [Wybór](ALFA_CCXIX.md) · [Amplituda](ALFA_CXCI.md) · [Kontrola modelu](check_alfa_ccxx.py)

**Projekt rozszerzenia pierwszej linii (212.1).** Przy danych CCXI, $\lambda_r=O(1)$ i tych samych wejściach analitycznych co w CCXII otrzymujemy
$$
 E_r=\max(M_d,J+S_r/W^2)+o(W^{-2}) \tag{220.1}
$$
bez warunku czasów regularnych. Przy połączeniu siodeł dopuszczamy $r-p=r^{o(1)}$ w dolnej granicy. Wzór nie zmienia definicji $S_r$ ani danych o liczności (91.5). To argument warunkowy, wymagający odrębnej kontroli deformacji i fazy. Nie zmieniamy przypadku rosnącej skali.

## 1. Droga, na której wystarcza dokładna wysokość

Zachowujemy oznaczenia CCXIX. Przy $|m-1/2|$ małym stosujemy jeden pion $\Re v=d=\Re v_*$. Przy $v=d+iy$ i $|y|\le\eta$ małym, przesuwamy **wewnętrzny** odcinek $[m-\rho,m+\rho]$ w zmiennej $X$ na wysokość $\Im X(v)$ z pionowymi łącznikami. Przesunięcie zależy od $v$. Tak jak w CLXVI §2 przesuwamy w momencie przed normalizacją. Z $X_v=O(1/D)$ i symetrii przesunięcie jest $O(|y|/D)$. Zatem $|\Im g|\le C\eta$ w prostokącie z zapasem do $\pi/2$ i $g'/D$ blisko dodatniej półosi.

Na przesunięciu piszemy $X=X(v)+x'$ dla rzeczywistego $x'$. Pochodna $S_X$ w $x'=0$ znika dokładnie. Jak w CLXVI §3 zachodzi
$$
 \Re(S(v,X(v)+x')-S(v,X(v)))\le-c\min(D|x'|^2,|x'|).
$$
Istotnie $-\Re S_{XX}\gtrsim D^2 e^{\Re g}$, co daje dolne ograniczenie $cD$ do odległości $1/D$ i dalszy spadek przez wklęsłość. Dalej rozpatrujemy $\phi(Y)=\Re H(d+i\sqrt Y)$, funkcję analityczną w $Y=y^2$ przez rzeczywiste współczynniki. Mamy $\phi''(0)=H''''(d)/12< -c$. Zmniejszamy najpierw $\eta$, następnie kartę parametrów, by $\phi''\le-c$ i $|\Im v_*|<\eta/2$. Przy $t\le0$ mamy $\phi'(0)=-H''(d)/2\le-c\sqrt{-t}$ przez $H'=t+w^2$. Przy $t>0$ mamy $\phi'(y_*^2)=0$, $y_*=\Im v_*\asymp\sqrt t$. Stąd
$$
 P-\phi(y^2)\ge c
 \begin{cases}
 \sqrt{-t}\, y^2+y^4,&t\le0,\\
 (y^2-y_*^2)^2,&t>0.
 \end{cases}\tag{220.2}
$$
To daje również górną osłonę z **dokładnym** $P$ przy $t=0$ bez użycia wzoru Gaussa.

Sprawdzamy pozostałe fragmenty względem tego samego $P$. Dla $\Re v=2$ graniczna część zależna od $y$ na osi rzeczywistej $X$ to $-\log(4+y^2)-4/(4+y^2)$ z jedynym maksimum w 0. Dla $|y|\ge\eta$ ma stałą stratę, która pozostaje po skróceniu karty wokół $m=1/2$ przez (36.3) i (219.1), gdy $X\le m+o(1)$. Przy dużym $|y|$ zostawiamy całkowalną potęgę. Dla $X<m-\rho$ i lewego łącznika wystarcza liniowa strata $d\rho$ z błędem malejącym po skróceniu karty i kosztem $O(1/D)$ dla przesunięcia. Na prawym łączniku $\Re g\ge c_\rho D$. Przy małym iloczynie na osi stosujemy (212.2), przy dużym CLVI §3. W prostokącie przy $|e^u Y_{\rm w}|>Kr$, gdzie $Y_{\rm w}$ oznacza wagę wykładniczą z CCXI, zanik jest $\gtrsim Kr$ przez zapas kąta, a dodatni wkład fazy wynosi $O(rb)$. W tym miejscu wracamy do sumy pierwotnej. Przy mniejszym iloczynie stosujemy (91.4) albo (191.1). Dla osobnej części w karcie otrzymujemy w logarytmie wariacji co najwyżej $rbP-D'_i+r^{o(1)}$ w pobliżu siodła. Dalsza część z dużym iloczynem jest zaniedbywalna bez wyłączania ceny. Tak wolno oszacować przegranych w (219.4), nawet gdy wypadną dokładnie w punkcie połączenia.

## 2. Zwycięska suma

Na przedziale CCXIX §4 mamy $|t_*|\ge B^{-4}=r^{-o(1)}$. Gałęzie siodła, $P$ i odwrotność zwycięskiego progu rozpatrujemy bez dalszego maksymalizowania. Mają przedłużenia na dyski o promieniach $\ge r^{-o(1)}$ z pochodnymi każdego ustalonego rzędu $\le r^{o(1)}$. Wystarczy wziąć dysk o promieniu małej stałej razy $|t_*|^2$ dla pierwiastka w CCXIX i zmniejszyć go o stałą potęgę $|t_*|$ dla odwrotności przez ograniczenie drugiej pochodnej i dolne ograniczenie pierwszej. Do $P$ stosujemy zespolenie części rzeczywistej według (219.2).

Łączymy wszystkie części z $|u_i-u_*|\le r^{-7/8}$ jak w CXCI. Oznaczamy zbiorczą amplitudę przez $\mathcal B$ i punkt jej badania przez $Y_*=N v_*/g'(X(v_*))$. Przy stałych $z,h$ pochodna dokładnego wykładnika po $u$ to $-Y_*$, druga ma moduł $\le r^{1+o(1)}$ na całej tej liście. Używamy porównania dokładnych wysokości z kosztami jak w CCXII §4, co daje
$$
 -D'_i+D'_*-\Re((e^{u_i-u_*}-1)Y_*)\le r^{-3/4+o(1)} .
$$
Dla części o wyższej cenie poza prostokątem wystarcza stała strata. Z (91.1)–(91.5) dostajemy (191.1). Na wspólnej drodze poza lokalną kartą stosujemy (212.2) z kosztem zmiany podstawy $O(r^{1/8}T^4)$ w logarytmie, jak w CCXII §4.

Na progu, przy $R_0=rb/D$, pochodna $Y_*/R_0$ po $h$ ma moduł $\asymp |t_*|^{-1/2}$ blisko połączenia. Istotnie $dt_*/dh$ jest oddalone od 0 przez (219.3) i odwrócenie progu. Pochodna $v(w_*)$ ma więc ten rząd, a w $(q/r)Dv/g'(X(v))$ współczynnik tej pochodnej dąży do $1/(k\ell^{k-1})$. Pozostałe pochodne cząstkowe są ograniczone. Można skrócić kartę, aby wykluczyć kasowanie. Otrzymujemy lokalną odwrotność o promieniu $\ge r^{-o(1)}$ w znormalizowanej zmiennej.

W CXCI §2 koszt odzyskania współczynnika przez tę odwrotność nadal wynosi $\exp(r^{o(1)})$ przez Cauchy'ego do rzędu liczności i (191.1). Na dysku $r^{-1/6}$ zmiana argumentu kosztuje w logarytmie $r^{1/8-1/6+o(1)}$. Na skali $r^{-1/5}$ obcinamy do $n_0=\lfloor r^{1/100}\rfloor$, z resztą $\le e^{-c n_0\log r}$. Maksimum modułu na odcinku jest $\ge e^{-r^{o(1)}}$ po wyłączeniu ceny, bo współczynnik rzędu $j=r^{o(1)}$ ogranicza się przez to maksimum razy $(n_0^2 r^{1/5})^j$ z Markowa. Ruch argumentu o $R_0 r^{-1/3}$ kosztuje względnie $O(n_0^2r^{1/5-1/3+o(1)})$ przez szereg Taylora wielomianu i tę samą nierówność. Dostajemy (191.2) z $h_*$, $Y_0$ i $\mathcal B_0=\mathcal B(Y_0)$.

## 3. Okna i prefaktor

Przy $|t_*|\ge r^{-o(1)}$ wokół wybranego rzeczywistego punktu lub obu sprzężonych stosujemy w zmiennych $(y,x')$ okna promienia $r^{-7/20}$. Przez (220.2) i §1 poza nimi strata wynosi $\ge r^{3/10-o(1)}$ w wykładniku. Na drodze przesuniętej do iloczynu $Kr$ pochłania to koszt $O(r^{1/8})+r^{o(1)}$ z (191.1)–(191.2). W oknie $|Y-Y_0|/R_0\le r^{-7/20+o(1)}$ także po zmianach parametrów z §4. Wyraz sześcienny w wykładniku kosztuje $r^{-1/20+o(1)}$.

Mieszana pochodna znika, bo $S_X(v,X(v))=0$ identycznie. Współrzędne są trójkątne z jakobianem jak w (166.3). Kładziemy
$$
 A=rb H(v_*),\quad C_v=rb H''(v_*),\quad
 C_x=N e^{g(X_*)}\big((g'(X_*))^2+g''(X_*)\big).
$$
Części rzeczywiste $C_v,C_x$ są $\ge r^{1-o(1)}$ przez (220.2) i §1, moduły $\le r^{1+o(1)}$. Wariacja Gaussa dzielona przez moduł całki kosztuje $r^{o(1)}$. Z wkładem przekątnej jądra model wynosi
$$
 Z=(-1)^p K_*(v_*/b,v_*/b)\sqrt{\frac q{2\pi\varepsilon}}\,
 \frac{b\,\mathcal B_0\, e^A}{\sqrt{C_v}\sqrt{C_x}} .\tag{220.3}
$$
Pierwiastki są główne. Zamrażamy $\mathcal B_0$ wyłącznie w modelu. Rzeczywista całka na oknie po włączeniu przekątnej ma przy ograniczonym $|Z|$ błąd bezwzględny $o(1)$ przez poprzednie osłony. Wariacja samej miary jest $\le r^{o(1)}$ z (217.1). Z CCXVII §§3–4 iloraz wyznaczników to $1+Z+o(1)$ na karcie rzeczywistej lub $1+2\Re Z+o(1)$ na zespolonej. W drugim przypadku współczynnik przy $|Z|^2$ jest $O(b^2)$ przez (101.3). Okna pozostają rozłączne.

## 4. Faza przy stałym module

Wybieramy $q_0$ całkowite najbliższe $q(h_*)$. W przypadku rzeczywistym jak w CXCI dobieramy $p=r$ lub $r-1$ przez znak $\mathcal B_0$ i ustawiamy $Z=-2$ zmianą $z$. W przypadku zespolonym nie zakładamy ograniczonego czasu obrotu z (167.2). Najpierw $p=r$. Następnie zmieniamy jednocześnie
$$
 (q,p)=(q_0+\xi,r+\xi),\qquad \xi\le0 .
$$
Do modelu (220.3) wstawiamy stały czynnik $(-1)^r$. Użyjemy wyłącznie **parzystych całkowitych** $\xi$ w rzeczywistych macierzach. Parametry $b,D,u,r$ pozostają stałe.

W przedziale $|\xi|\le r^{o(1)}$ zmiana parametrów znormalizowanych i położeń siodeł jest $r^{-1+o(1)}$ przy ustalonym $z$. W środku przedziału czasu logarytm modułu modelu wynosi $O(r^{o(1)})$ z (191.1)–(191.2) i osłon prefaktora. W otoczeniu $|z-z_*(h_*)|\le r^{-1+1/100}$ mamy $\partial_z\Re A\le-c rb$. Istnieje więc gładki wybór $z(\xi)$ z $|Z|=1$ w odległości $r^{-1+o(1)}$ od środka. Tak samo istnieje wskazany czas przy siodle rzeczywistym. Wszystkie zmiany kosztują w wykładnikach pozostałych części $\le r^{1/100+o(1)}$, co pochłania (219.4). Również w pobliżu $t=0$ dla przegranych wystarcza ograniczenie pierwszych pochodnych z (219.2).

Sprawdzamy prędkość fazy. Pochodne logarytmu niezależnego od $e^A$ prefaktora w (220.3) są $r^{-1+o(1)}$ po $\xi$ i $r^{o(1)}$ po $z$, przez (36.3), model (20.3), §2 i dolne osłony §3. Zależność $\mathcal D$ dotyczy gładkiej amplitudy modelowej pierwszej wagi. Używamy analityczności na stałym obwodzie z XXXVI, bez różniczkowania błędu jądra. Przy $\xi$ zmiennym mamy
$$
 A=-q\Re\ell_{\rm RH}-2(q-p)\log(v_*/b)+q R(v_*/b)
       +qb v_*X_* - e^u Y_{\rm w}(X_*) .
$$
Tutaj $\ell_{\rm RH},R$ są z (36.3). Różniczkujemy przy stałych $v_*,X_*$ przez stacjonarność. Wyraz logarytmiczny ma stały współczynnik, $\partial_\xi L=L/[q(1+L)]$, $\partial_\xi s=-s/q$. Pierwszy wyraz daje $2\varepsilon+O(T^{-2})$, trzeci $-2b/v_*+O(b/T+b^2)$, czwarty $b v_*X_*$, ostatni $O(b/T)$ przez $e^uY_{\rm w}=N v_*/g'$. Urojone części tych reszt zawierają dodatkowy czynnik $y_*=\Im v_*$ przez rzeczywiste współczynniki i $|\Im X_*|\le C y_*/D$. Zatem
$$
 \Re A_\xi=\frac{2+o(1)}{kT},\qquad
 \Im A_\xi=O(b y_*),\qquad
 \frac{A_z}{rb}=-v_*+o(1),\qquad
 \frac{\Im A_z}{rb}=-(1+o(1))y_* .
$$
Dwie ostatnie równości wynikają z (219.1) z pochodnymi, przez odjęcie wartości w $\Re v_*$ dla części urojonej. Stacjonarność usuwa pochodną pierwiastka. Po skompensowaniu modułu otrzymujemy
$$
 \frac{d}{d\xi}\arg Z(z(\xi),\xi)
 =-\frac{2+o(1)}{kT}\frac{y_*}{\Re v_*} .\tag{220.4}
$$
Rzeczywiście odejmujemy od pochodnej fazy po $\xi$ iloczyn pochodnej fazy po $z$ i ilorazu pochodnych logarytmu modułu po $\xi,z$. Ponieważ $bT\to0$, człon $O(b y_*)$ jest mniejszy. Błędy prefaktora są pomijalne także względem $y_*/T$, bo $y_*\ge r^{-o(1)}$.

Na odcinku długości $C T/y_*(0)=r^{o(1)}$ iloraz $y_*(\xi)/y_*(0)$ dąży jednostajnie do 1 przez §2. Dla dużego stałego $C$ faza przechodzi więcej niż jeden pełny obrót, a krok parzysty zmienia ją o $o(1)$. Wybieramy $\xi$ z $Z=-1+o(1)$. W tym czasie iloraz wynosi $-1+o(1)$. Na prawym końcu przedziału czasu $|Z|$ dąży do zera szybciej niż każda ujemna potęga i iloraz wynosi $1+o(1)$. Użyto tych samych całkowitych $p,2q$ przy obu czasach. Nadal $p\le r$ i $1-p/q\sim b$, więc obowiązuje pas CCXVII.

## 5. Złożenie

Przy remisie ze skokiem i zwycięstwie grupy obowiązuje zwykła karta CCXII §4, z zapasem nad skokiem $r^{1-o(1)}$ z CCXIX. Przy zwycięstwie skoku bierzemy środek przedziału, $h=h_J(z)$ i zaokrąglamy. Parzystość dobieramy według CXCII §2. Zmiana czasu o $\pm r^{-1+1/100}$ daje oba znaki wysokości z zapasem $\gtrsim rb\, r^{-1+1/100}$, pochłaniając $O(T)$ w logarytmie prefaktora i koszty zaokrąglenia. Wybieramy masę 2 i prawy koniec jak w CLXV §3. Względny rachunek początku cięcia pozostaje ten z CXCII. W pozostałych przypadkach stosujemy CCXII albo §§1–4 powyżej.

Przesunięcie poziomu po wyborze $h_*$ kosztuje $r^{-1+o(1)}$ w $E_r$. Zmniejszamy kartę wokół $z_0$, potem wysyłamy $z_0\downarrow0$ po przejściu po rzędach. Przy braku stałego zapasu nad $M_d$ działa CCXII §3. Razem z niezmienioną górną granicą CCXII §2 daje to (220.1). W szczególności nie wnioskujemy o kontroli fazy z samej ciągłości obwiedni. Dołączony test sprawdza rachunek modelowy, nie weryfikuje osłon dla dokładnych całek.
