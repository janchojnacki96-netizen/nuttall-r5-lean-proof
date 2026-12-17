# Alfa LXVIII · norma Cauchy'ego przy zlewaniu się końców

17 grudnia 2026 · [XX.2](ALFA_XX.md) · [XXIII](ALFA_XXIII.md) · [Skale](ALFA_XL.md) · [Dalszy krok](ALFA_LXIX.md)

**Audyt wewnętrzny i uzupełnienie XL §3.** Dla geometrii [XXXIX §§2–3](ALFA_XXXIX.md) z rozszerzeniem [XLV §1](ALFA_XLV.md) wystarczała osłona przez potęgę $1/b$. Poniżej otrzymujemy normę ograniczoną niezależnie od $b$ przy wyborze brzegów opisanym w §2. W dowodzie nie stosujemy XXIII.1 do całego łuku z jedną stałą dla ilorazu długości do cięciwy. Taki iloraz dla końców $a\pm ib$ rośnie jak $1/b$.

## 1. Dane geometryczne i znaczenie skal

Zachowujemy $T^2=(w-a)^2+b^2$, $A=a+ib$, $b\to0$, $a\to-2$, $b^2\sim8h$, $\varepsilon B=o(b)$ oraz $B=\log(1/\varepsilon)$. W zakresie używanym dalej $b^{-1}$ jest ograniczone potęgą $\log q$. Odcięte wyjścia biegną promieniowo na długości $b^4$. Grubość dostępnej rury analityczności jest porównywalna z $b^6$. Ustalamy
$$
 \rho=b^{12}\quad\text{w karcie }L_A=(-3\varphi/4)^{2/3},\qquad
 \delta=b^{35/3}\quad\text{dla zmiennej }w .
\tag{68.1}
$$
Na dolnym końcu używamy fazy z odjętym okresem zgodnie z XXIII §2.

Współrzędne $z=(w-a)/b$ i $l=L_A/b^{4/3}$ dają przy $z=i$ regularną kartę na stałej skali. Istotnie (39.3)–(39.4) po wyłączeniu pierwiastka dają analityczny współczynnik z niezerową granicą. Całkowanie i potęga $2/3$ dają $\varphi=b^2(-4/3)l^{3/2}$ na właściwej gałęzi, $|L'_A|\asymp b^{1/3}$ i ograniczone pochodne przeskalowanej karty oraz odwrotności na mniejszych dyskach. Używamy przeciwobrazu $|L_A|=\rho$. W skali $z$ promień wynosi co do rzędu $\delta/b=b^{32/3}$, więc w skali fizycznej jest porównywalny z $\delta$. To samo dotyczy drugiego końca.

Podajemy dokładnie pozostałe wejścia z XXXIX. Dla dużego stałego $M$ część $|w-a|\le M b$ po podziale przez $b$ jest rodziną dwóch oddzielonych regularnych wykresów, z ograniczonymi pochodnymi na skończonym pokryciu i z kartami w końcach. Na $M b\le |w-a|\le\eta$ dla małego stałego $\eta$ są dwie gałęzie w rozłącznych klinach przy kątach $\pm\pi/4$. Po podzieleniu przez $t$ na każdym powiększonym pierścieniu $t/2\le |w-a|\le 4t$ otrzymujemy wykresy z ograniczoną długością, krzywizną i stosunkiem długości do cięciwy na każdej gałęzi. Wynika to z (39.5) wraz z pochodną kątową i dalszymi pochodnymi przez Cauchy'ego na węższym klinie. Na tych pierścieniach $|\varphi'|\gtrsim t$, $|\varphi''|\lesssim1$. Poza nimi wystarczają karty na stałych zbiorach rozdzielonych od $-2$. Podziały dobieramy z zakładką na obu przejściach. Sprawdzamy normę pod tymi hipotezami o konstrukcji łuku, bez założenia o normie dla zmiennego konturu.

## 2. Soczewka o stałej szerokości fizycznej co do rzędu

Wewnątrz obu dysków zachowujemy promienie Airy'ego $\pm2\pi/3$. Od okręgów na zewnątrz w kartach końców bierzemy $L_A=-x\pm i\sqrt3\,\rho/2$, $\rho/2\le x\le c b^{4/3}$, z małym stałym $c$. Po podzieleniu przez $b^{4/3}$ jest to konstrukcja XXIII z parametrem $\delta/b$. Mamy
$$
 \Re\varphi\gtrsim \rho\sqrt{x+\rho}\gtrsim b^{18}.
$$
Fizyczne odsunięcie normalne jest porównywalne z $\delta$. Na końcu tej karty w skali długości $b$ gładko przechodzimy do odsunięć $\pm\delta$ na pozostałym łuku. W każdym przeskalowanym wykresie o rozmiarze $t$ odsunięcia i ich dwie pochodne w zmiennej przeskalowanej mają osłonę $O(\delta/t)$ w jednostkach tej karty. Poza obiema kartami końcowymi faza po odpowiedniej stronie rośnie o co najmniej $c' t\delta$ przez pochodną normalną i błąd $O(\delta^2)$. Tutaj $t\gtrsim b$, więc $t\delta\gtrsim b^{18}$. Na wyjściach od okręgów do odcięcia (39.6) daje zanik o wykładniku na jednostkę $q$ co najmniej $c'b^{1/2}\delta^{3/2}=c'b^{18}$. Kąt wyjścia w karcie ma graniczny moduł $\pi/6$, a jego zmiana w dysku to $O(\delta/b)$. Jest zapas także przy przenoszeniu skoku z osi dodatniej.

Niech $\Gamma_b$ oznacza dwa okręgi w kartach, oba brzegi poza nimi oraz dwa wyjścia od okręgów do odcięcia. Nie wliczamy łuku $K$, gdzie skok ilorazu jest identycznością.

## 3. Dowód osłony operatora

**Lemat LXVIII.1.** Przy danych §1 dla powyższego wyboru
$$
 \|\mathcal C_\pm\|_{L^2(\Gamma_b,|dw|)\to L^2(\Gamma_b,|dw|)}\le C .
\tag{68.2}
$$

Dzielimy $\Gamma_b$ według odległości od $a$. Pierwszy blok obejmuje koło do promienia $M b$, kolejne pierścienie mają promienie wewnętrzne $2^j M b$ do skali stałej. Ostatnie fragmenty łączymy w jeden blok z promieniem porównywalnym ze stałą. Granice można zmienić o stały czynnik tak, by na przejściach mieściły się w powiększonych kartach. Każdy blok ma długość $O(t_j)$, gdzie $t_j$ to jego skala. W pierwszym wliczamy okręgi i całe wyjścia. Po rozcięciu na bloki stosujemy rzuty przez mnożenie przez funkcje charakterystyczne. Na sztucznych granicach interesuje nas norma całego lokalnego operatora ograniczonego do dwóch zbiorów.

**Ten sam blok i bliskie skale.** Dla ograniczonego odstępu indeksów mamy stałą liczbę kart na sumie powiększonych bloków po zmianie skali. Na jednym brzegu odejmujemy jądro $1/(t-s)$ jak w XXIII §3. Wykresy skalowane mają ograniczoną drugą pochodną, więc różnica jest ograniczona. Dla przeciwnych brzegów w jednej karcie parametr odsunięcia w tej skali wynosi $d=\delta/t_j$. Po odjęciu $1/(t-s+i\sigma d)$, ze znakiem zgodnym z różnicą przesunięć, otrzymujemy dokładnie majorantę
$$
 C\left(1+\frac{d}{(|t-s|+d)^2}\right)
$$
z (23.2). Całki w obu kierunkach są ograniczone, a odjęty operator ma normę $\le2\pi$ przed podzieleniem przez $2\pi i$. Zmiana skali przez podobieństwo nie zmienia normy. Dwa kliny poza pierwszym blokiem są oddzielone na przeskalowanym pierścieniu, więc dla różnych klinów wystarcza osłona modułu. Dla kawałków przy końcu zakresu skal stosujemy wspólną kartę z zakładką albo stały odstęp w tej skali.

W pierwszym bloku zmieniamy skalę przez $b$. Końce są w $\pm i$, a okręgi mają rozmiar $d=\delta/b$. Wyjścia są krótsze niż stała, mają długość $b^3$ i odległość kątową od brzegów ograniczoną od dołu. W sensie osłony w XXIII §3 skrócenie wyjścia jest rzutem. Przy węźle na okręgu w skali $d$ stosujemy $C/(s+t)$ dla długości od węzła i test Schura z wagą $t^{-1/2}$. Powyżej trzech promieni całka z kwadratu jądra na parze okrąg–krzywa jest $O(d\int_{3d}^\infty t^{-2}dt)=O(1)$. Na parze wyjście–brzeg kierunki pozostają rozdzielone, więc ponownie działa $C/(s+t)$. Obie karty końcowe są rozdzielone w skali $b$. W ten sposób bloki bliskie mają normy ograniczone niezależnie od $b$.

**Odległe skale.** Dla $t_i\ll t_j$ odległość jest co najmniej $c t_j$. Z osłony Hilberta–Schmidta w obie strony dostajemy
$$
 \|\mathbf1_i\mathcal C\mathbf1_j\|_{2\to2}
 \le C\frac{\sqrt{t_i t_j}}{t_j}
 \le C' 2^{-|i-j|/2}.
\tag{68.3}
$$
Na ciągu norm $L^2$ bloków wystarcza splot z sumowalnym ciągiem, również po dodaniu skończonego pasa bloków bliskich. Reguła brzegowa dodaje $\pm I/2$ poza węzłami, jak w XXIII. Dowód (68.2) nie wprowadza czynnika liczącego pierścienie.

**Granica zastosowania.** Dla oddzielonych końców, w tym w LXI, stosujemy bezpośrednio XXIII §§1–3. Dla zlewających się końców nie powiększamy $h$ z (63.3) i nie używamy jednego wykresu łączącego oba końce. Skoki, błąd jądra oraz zmianę wagi na tej samej drodze sprawdza [LXIX](ALFA_LXIX.md).
