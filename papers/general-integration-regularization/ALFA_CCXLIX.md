# Alfa CCXLIX · jeden wybór przy różnych skalach i kosztach

17 grudnia 2026 · [B2, B4, B7](PLAN_ABC_PO_CXCVIII.md) · [Faza](ALFA_CCXLVII.md) · [Skala pojedynczej grupy](ALFA_CCXLVIII.md) · [Dokładność](ALFA_CCL.md)

**Twierdzenie warunkowe do audytu.** Przy wejściach CCXII i osłonach CCXLVII–CCXLVIII, w klasie CCXI z $M_d,c\to0$, w tym dla wielomianów CCXLVII, otrzymujemy następującą regułę. Dane liczymy przed rozdrobnieniem. Przy $dT<u_i<T$ kładziemy $\ell_i=Z_i/b^2$, $\delta_i=D_i/(rb)$. Używamy $I_i,V_i,B_i$ z CCXLVIII.
$$
 Q=\max\left(\{M_d,J\}
 \cup\{J+[\Psi(\ell_i)-\delta_i/2]/W^2:0<\ell_i<1/2\}
 \cup\{(I_i-B_i)/V_i:\ell_i\ge1/2\}\right),
 \qquad E_r=Q+o(W^{-2}). \tag{249.1}
$$
Na zatrzymanej liście $M_d$ jest z (77.5). $J$ pochodzi z pełnej funkcji. $E_r=kT(m_f(r)-2r)/(2r)$. W szczególności błąd jest $o(H_r^2)$, bo $H_r=\max(M,J)\ge J\sim1/W$. Nie przypisujemy samemu warunkowi $M_d\to0$ konsekwencji $c\to0$. Przy (190.1) oraz $M\to0$ wynika ona z CXC. Przy dodatnim profilu granicznym zachowujemy dokładność $o(1)$ z CXCII.

## 1. Porównanie pojedynczych progów

Przy ograniczonym $\ell_i$ do porównania z $J$ wystarcza $\ell_i\ge\epsilon$ i $\delta_i\le K$ na każdym ograniczonym przedziale pozycji, przez CLVI i CCXII. Dla $\ell_i\ge1/2$ ograniczonego mamy $V_i=\log(1/b)+\frac12\log(2/\ell_i)+o(1)$, $I_i=1+o(W^{-1})$, $B_i=(1+o(1))\delta_i/(2W)$. Z CLVIII wynika
$$
 (I_i-B_i)/V_i=J+[1+\tfrac12\log(\ell_i/2)-\delta_i/2]/W^2+o(W^{-2})
$$
dla ograniczonych cen względnych. Jest to ta sama wartość co w CCXI. Poniżej $1/2$ trzeba użyć rzeczywistej gałęzi $\Psi$. Przy $c_{\rm v}$ działa maksimum z $J$. Dodatnia cena przesuwa miejsce remisu do $\Psi=\delta_i/2$. Przy $\ell_i\to0$ działa CLVI.

Przy $\ell_i\to\infty$ z (248.2) i twierdzenia o wartości średniej próg różni się od $(I_i-B_i)/V_i$ o $o(W^{-2})$ w obszarze mogącym wygrać. Gdy $EU$ jest za duże, grupa ma stratę jak w CCXLVIII §1. Gdy cena jest za wysoka, wystarczy osłona na dolnym końcu zakresu $E\ge J-o(W^{-2})$. W obu skalach porównania są jednostajne w sensie ciągowym. Gdyby któreś zawiodło o stałą razy $W^{-2}$, wybieramy jeden naruszający indeks na każdym rzędzie i podciąg z granicą $\ell_i$ w $[0,\infty]$. W ostatnim przypadku wybieramy dalej granicę $\log(1/\rho)/W$. Dokładnie to rozdziela przypadki z CCXLVIII. Zachowanie przy oscylacjach nie wymaga zbieżności zwycięzcy.

Rozdrobnienie na przerwach $1/r$ zmienia zewnętrzne położenia o $r^{-\alpha+o(1)}$ w $u$ i minimalną cenę o $r^{o(1)}$ przez (91.3). Pochodne progów po położeniu w potrzebnym zakresie są ograniczone potęgami $T$, również przy połączeniu przez (219.2). Dla $M_d$ stosujemy CXIX §1. Zatem zmiana maksimum to $o(W^{-2})$. Dla każdego stałego $\eta>0$ na poziomie $Q+\eta/W^2$ mamy stratę dla wszystkich części, skoku i zatrzymanego prostokąta. Przy późniejszych czasach stosujemy odpowiednio CCXX §1 i CLXIII, CCXLVIII oraz CXIX §2. Przy ograniczonej skali i poziomie powyżej karty $J+O(W^{-2})$ wystarcza monotoniczność (36.3) na drogach dalekich. W całym pasie koszt w logarytmie od sumowania jest najwyżej $O(T)$, a minimalny zapas w wykładniku to $r/T^{O(1)}$. Pozostałe rozmiary obejmuje redukcja B1. To daje górę.

## 2. Dolna granica na jednym przedziale czasu

Używamy wspólnej zmiennej $E$, $q(E)=r+rE/(kT)$ i $p=r$ przed zaokrągleniem. Dla $\theta\in[T^{-6},2T^{-6}]$ porównujemy dokładne progi $e_i(\theta)$ z równania rzeczywistej wysokości równej cenie oraz próg skoku z CCXIX §3. Wystarczy zatrzymać progi oddalone od $Q$ w zerze o $\le 2/W^2$ i mogące znaleźć się w tym pasie. Jego dolny koniec jest dodatni. Po powiększeniu pasa do $3/W^2$ równania istnieją na całym przedziale dla bliskich kandydatów. Pozostałe wystarczy ograniczyć na niższym poziomie. Dla zatrzymanych grup stosujemy (89.3) z $C=kL(1-r/q(E))$. Przejście od stałego $q$ do tej zmiennej zmienia graniczną mapę (89.4) o $o(1)$ w każdym ustalonym $C^m$ również po parametrach $x=u/T,b'=kTD_i/(2rx)$, bo $\partial_E\log q=O(1/T)$ i $C_E=1+O(W/T)$. Stąd zachowuje się dowód (89.6). W przypadku $x\to0$ kandydat musi spełniać $k=k_c$, $x\gtrsim 1/W$ przez (89.5). 

Dla ograniczonego $\ell$ na karcie $h=W^2(E-J)$, $z=\theta/b^2$ progi mają ograniczone nachylenie, a dla rosnącego $\ell$ z (248.2)
$$
 -e_i'(\theta)=(1+o(1))
 \frac{E+(\pi/(2\sqrt2))\rho^a}{2U\rho^2},\qquad E=e_i(\theta). \tag{249.2}
$$
Powyższe wzory są jednostajne w naszym czasie, bo $\theta/\rho^2\le O(T^{-4}W^2)$ dla aktywnych grup. Moduły wszystkich nachyleń są $O(T^2 W^2)$, zatem ruch kosztuje $o(W^{-2})$. Skok ma ten sam rząd osłony przez CCXIX. W szczególności można wybierać czasy znacznie bliżej zera niż w CCXI.

**Rozdzielenie.** Niech $n$ liczy części, $B=T+n$ i $B_0=B^K$ dla dostatecznie dużego stałego $K$. Wykluczamy kontakty z połączeniem jak w CCXIX przy $|t|\le B_0^{-4}$. W pasie bliskości progów porównujemy najpierw nachylenia przy tym samym $E$. Dla równań z ceną addytywną nachylenie $-P_\theta/P_E$ nie zależy od ceny przy ustalonym $E$.

- Dwie pozycje z ograniczoną skalą obsługuje CCXIX §3. Poza połączeniem wystarcza ścisła monotoniczność $2\Psi'$ z pochodną oddzieloną od zera na zwartych zakresach. Przy przejściu przez połączenie całkujemy po obu stronach ciągłego nachylenia. Ze skokiem można mieć prawie równe nachylenia tylko przy $\ell-z\to1$ i wtedy drugie pochodne mają przeciwne znaki.
- Dla $\rho/b\to\infty$ logarytm modułu nachylenia przy stałym $E$ ma pochodną po $\log\rho$ równą $-2+1/U+a K_1\rho^a/(E+K_1\rho^a)+o(1)$, $K_1=\pi/(2\sqrt2)$, przez (248.2). Jest ona $\le-1$ dla dużych rzędów. Moduł rośnie do nieskończoności przez $\rho^{a-2}/U\to\infty$. Na odcinku między dwiema takimi pozycjami $EU$ pozostaje ograniczone. Ponieważ $|du/d\log\rho|=2kT\rho^{2k}$, różnica nachyleń jest co najmniej $T^{-O(1)}|\Delta u|$.
- Przy jednej skali ograniczonej, w tym dla skoku, i drugiej rosnącej mamy $E=J+O(W^{-2})$. Nachylenie z (249.2) jest wtedy $o(1/(W^2 b^2))$. Dla $\rho\le T^{-1/2}$ wynika to z $U\asymp W$ i $b/\rho\to0$, dla większej z samego $\rho^{-2}<T$. Zatrzymane prostokąty mają nachylenia ograniczone, więc także oddzielają się od obu rodzajów końca.

Formalnie dla par z końcem usuwamy $|e_i-e_j|\le B_0^{-10}\min(1,|\Delta u|)$, dla skoku zastępujemy minimum przez 1. W tych pasach błąd zastąpienia poziomów wspólnym wynosi co najwyżej $T^{O(1)} B_0^2 |e_i-e_j|$ przez pierwiastek w (219.2). Współczynniki $T^{O(1)}$ mają stałe wykładniki, więc wybór $K$ je pochłania. Dowód długości z CCXIX §4 daje po zsumowaniu $T^{O(1)}(n+1)^3 B_0^{-4}=o(T^{-6})$, po zwiększeniu $K$. Podział na powyższe przypadki jest jednostajny przez argument podciągowy zastosowany do par naruszających osłonę. Dla dwóch zatrzymanych progów stosujemy (89.6) z $e=1/20$ i pełną odległością parametrów. Można wybrać środek poza dwukrotnie szerszymi złymi pasami. Na odległości $2r^{-1/5}$ od środka wszystkie nierówności pozostają w mocy. Dla bliskich pozycji wynika to z ograniczenia pochodnych różnic przez $r^{o(1)}(|\Delta u|+|e_i-e_j|)$ poza wyciętymi kontaktami, przez równanie na nachylenia. Dla par zatrzymanych stosujemy XCII §1.

## 3. Suma i znak

W tym oknie zwycięzca jest stały. Poza odległością $r^{-7/8}$ w $u$ strata w wykładniku jest $\ge r^{1/16}$ przez §2, (89.3) i (248.2). Porównując nawet dwóch różnych rodzajów grup używamy rozdrobnienia z zachowaniem przerw. W otoczeniu granicy $dT$ po obu stronach można użyć jednego prostokąta CXIX, a na rzeczywistym ciągu $c\to0$ między obiema listami jest luka. Przy zwycięstwie skoku stosujemy CCXX §5. Na początku cięcia porównanie pełnego skoku jest względne po wyłączeniu działania jak w CXCII §2. Tam $A_i\ge r^{1-o(1)}$ dla usuniętych grup. Czas $T^{-6}$ leży wewnątrz początkowego odcinka skoku, $\theta/b^2\to0$ i maksimum po przeskalowaniu pozostaje wewnętrzne.

W pozostałych przypadkach łączymy sąsiadów **przed** modułem. Wzdłuż zwycięskiego progu zmieniamy $\theta$, z $q=q(e_*(\theta))$. Na zatrzymanej karcie logarytm modułu argumentu $Y_*$ ma pochodną $l^2/(1-\theta)+o(1)$ z XCII §1, gdyż $\partial_\theta\log q=O(1/T)$. Na ograniczonej skali używamy CCXX §2 lub CXCI §2. Na rosnącej skali $Y_*/(r\rho/D)$ ma granicę $i\sqrt{2/(1-z)}/k$ z jedną pochodną po $z$ przez (166.1), (249.2) i $q/r\to1$. Jej pochodna nie znika. Po zmianie parametru na $\theta$ odwrotności pozostają na dyskach o promieniach $\ge r^{-o(1)}$. Dla wszystkich kart $\partial_u A=-Y_*$, $\partial_u^2 A=O(r^{1+o(1)})$ na wspólnej drodze w siodle. Zatem działają (191.1) i wybór (191.2) na przedziale $\theta$ promienia $r^{-1/5}$. Przy bliskim przegranym z ceną poza pasem wystarcza jego większy ubytek. Na drodze CCXLVIII dodatkowy koszt zmiany bazy do $rT^4$ to $O(r^{1/8}T^4)$, pochłonięty poza oknami przez $r^{3/10-o(1)}$.

Zaokrąglamy $q$ i dobieramy $p$ jak w CCXLVII w razie połączenia, jak w CXCI w pozostałych przypadkach końcowych. Dla $\rho/b\to\infty$ mamy $-\Im S_z\to\sqrt2$ i $-\Re S_z=o(1)$ przez (166.1) i (248.2), więc po ustawieniu modułu wystarcza obrót (167.2) z (170.1). Dla prostokąta stosujemy (93.3)–(93.4). Okno korekty czasu $r^{-1+1/100}$ pochłania koszty zaokrąglenia, mieści się w dodatnich czasach i zachowuje stratę przegranych. Każdy wybór daje dwa przeciwne znaki dla jednej pary całkowitej. Zmiana $E$ od $Q$ wynosi $o(W^{-2})$. To daje dół (249.1).

**Reguła usuwania.** Usunięcie kandydatów z maksimum zachowuje wynik na żądanej skali dokładnie wtedy, gdy spadek maksimum jest $o(H_r^2)$. Dotyczy to obliczenia profilu przy zachowaniu pełnego $J$. Nie jest to zezwolenie na usunięcie składników z funkcji w dowodzie znaku. Przy $L_r=rb$ cena względna zanikająca, stała dodatnia i rozbieżna daje odpowiednio pomijalną zmianę, odjęcie połowy ceny względnej w jednostkach $W^{-2}$ i wyłączenie. Przy $L_i=r/(kTU_i)$ spadek względem zerowej ceny wynosi dokładnie $(D_i/L_i)/(2U_iV_i)$. Przy rozbieżnym ilorazie porównujemy pozostałą wartość z konkurentami. Żadna granica ilorazu nie zastępuje tego porównania dla wszystkich skal.
