# Alfa CCL · liczność, dokładność i zaokrąglenie

17 grudnia 2026 · [Plan B](PLAN_ABC_PO_CXCVIII.md) · [Reguła wyboru](ALFA_CCXLIX.md) · [Test rachunków](check_alfa_ccl.py)

## 1. Rozszerzenie liczności B6

Podajemy wystarczający zakres potęgowy przy (190.1), dla którego nie trzeba stosować wyboru przy podwójnym pierwiastku. Utrzymujemy analityczne wejścia B1 dla pojedynczej wagi, skoku, jądra i sum pierwotnych z XXXV. Nie zakładamy (91.5). Liczymy węzły z krotnościami. Niech $m\ge1$ będzie maksymalnym rzędem pochodnej z dowodu (89.6) na prostokącie CXIX, powiększonym o potrzebne karty wewnętrzne. Prostokąt wybieramy **przed** wykładnikiem liczności. Przyjmijmy
$$
 n(X)=O(X^\beta),\qquad 0<\beta<\min(1/2000,1/(100m)).
 \tag{250.1}
$$
To wystarczający, niewyostrzony warunek. Przy dodatnim profilu granicznym stosujemy ten sam argument na ustalonym zwartym zakresie aktywnych położeń, z jego własnym $m$. Przy zanikającym profilu $d$ wybieramy jak w CLXXI. Podział (99.1) ma $\alpha=1/2$. Przy tych założeniach projekt (192.1) zachowuje dokładność $o(H_r^2)$, także dla CCXLVII §3. W rozszerzeniu CCXLIX z **dowolnymi** cenami pozostawiamy (91.5).

1. Grupa zaczynająca się przy $u$ ma szerokość $O(e^{-(1/2-\beta)u})$ przez sumowanie kroków do $u+1$. Po rozdrobnieniu odległość części jest $\ge1/r$, szerokość względna części $O(r^{-1+\beta})$. Dla $A\le Cr$ koszt porównania cen przez (91.2) jest $O(r^{2\beta}T)$, z uwzględnieniem silni. Na zatrzymanej liście zmiana $x=u/T$ wynosi $O(1/T)$, przy $x\to0$ używamy (89.5) oraz (190.1), po podzieleniu kosztu przez $x\gtrsim 1/T$. Przy $u/T\to1$ przesunięcie kosztuje $r^{-1/2+\beta+o(1)}$ razy potęgę $T$. Jeżeli skrajne $\ell$ ma granicę dodatnią lub nieskończoną, koszt najtańszej części pozostaje $o(r/T^j)$ dla każdego stałego $j$ przez $Tc^{2k}\gg W$ i (190.1). Istnienie skoku daje CXCIII.
2. Przy $\le Cr^\beta$ częściach liczba par jest $O(r^{2\beta})$. W (89.6) ubytek długości to $O(r^{2\beta-1/(20m)})$, w CCXXIII §2 to $O(r^{2\beta-1/20})$. Oba mieszczą się nawet w budżecie $o(T^{-6})$. W przypadku (190.1) przy skończonym $\lambda>0$ skrajna pozycja z ceną względną zero dominuje wszystkie mniejsze. Przy remisie ze skokiem można wybrać czas regularny z CCXI §1. Przy $\lambda=1/2$ mały dodatni stały $z$ daje rzeczywistą kartę z zapasem. Przy $\lambda\to\infty$ działa CLXXIV z $\ell=1$. Nie potrzebujemy $B^{-4}$ z CCXIX. Po wyborze stałego zapasu i czasu przechodzimy do granicy, potem zmniejszamy zapas.
3. Na $|y|\le rT^4$ szerokość części kosztuje $O(r^\beta T^4)$ w logarytmie. Projekcja zwycięskiej części i powrót do zera w (191.1) kosztują łącznie $O(r^{2\beta}T+r^\beta T^4)<r^{1/400}$ dla dużych $r$. Znana jest więc pochodna rzędu $\le Cr^\beta$ po normalizacji o module przynajmniej $\exp(-r^{1/400})$, z dopuszczalną zmianą stałej w wykładniku. Przejście przez lokalną odwrotność i Markowa do tego rzędu kosztuje dodatkowo $O(r^\beta T)$. Obcięcie stopnia $r^{1/100}$ ma błąd $\le\exp(-c r^{1/100}T)$ przez dysk $r^{-1/6}$ i odcinek $r^{-1/5}$. Współczynnik ruchu w (191.2) to $O_{\log}(r^{2/100+1/5-1/3})$. Na zatrzymanej karcie pierwszego rodzaju z XCII używamy identycznego obcięcia w zmiennej czasu. Przy łączeniu szerokości $r^{-7/8}$ dopłata poza oknem to $O(r^{1/8}T^4)$ wobec straty $r^{3/10-o(1)}$.
4. Po zsumowaniu osobnych przegranych dopłata logarytmiczna to $O(T)$, a strata $\ge r^{1/16}$. Okno czasu $r^{-1+1/100}$ pozwala pokryć $r^{1/400}$ w logarytmie na zwycięskiej drodze, bez utraty separacji. Błąd względny Gaussa stosujemy raz do **połączonej** amplitudy, unikając mnożenia go przez liczbę wyrazów. Na odległych odcinkach z nieograniczonym argumentem pozostaje wielomianowy wzrost XXXV. To sprawdza zamiany kosztów w (171.1), (190.3), (191.1)–(191.2) i CXCII. W szczególności nie wnioskujemy o drugiej poprawce z samego $o(1)$.

**Porównanie z innymi metodami.** Na zwartym zakresie z czułością działania $\asymp R=r/T$ dla błędu $o(H_r^2)$ potrzeba kosztu $o(RH_r^2)$. Przy $k_c$ i $x\to0$ czułość jest $\asymp Rx$, z $x\gtrsim H_r$ dla aktywnego kandydata. Wystarczy wtedy $o(RH_r^3)$. Przy końcu w zmiennej $E$ czułość jest rzędu $RU$ lub $RW$. W CCV samo $S_{J'}=o(R)$ nie zapewnia pierwszego z ostrzejszych budżetów. Przy (250.1) $S_{J'}=O(r^\beta W)$, a dopłata $O(r/T^2)$ za szerokość bloku z CCV mieści się nawet w $o(R/W^3)$. W CCXXVI $L_q=RW^2/T=o(R/W^3)$, lecz odzyskanie tam korzysta ze szczególnej reprezentacji ogona. Nie wynika stąd wersja (249.1) dla wszystkich szeregów z $n(X)=o(X)$.

## 2. B8 · co daje dokładność

| Dane | Pierwszy wyraz lub przybliżenie dla $E_r$ | Reszta |
|---|---|---|
| (190.1), profil oddzielony od zera | $M$ | $o(1)$ |
| (190.1), profil zanika | $H_r$ w pierwszym rzędzie, $Q_r$ z (192.1) w drugim | $o(H_r^2)$ po drugiej poprawce |
| CCXI, $M_d,c\to0$, w tym $\xi\to0$ | $Q$ z (249.1), zawsze $\ge J$ | $o(W^{-2})$ przy osłonach CCXLVIII |
| Stały zapas (213.1) lub warunki CLVII | $\max(M_d,J)$ | $O(W/T)$ |

Przy (190.1) na ciągach z $M\to0$ i $\lambda\to\infty$ mamy $1/U\gg W^{-2}$, a $1/U$ może być porównywalne z $1/W$. W (249.1) pozostawiamy dokładną wartość (77.1). Zastąpienie jej przez $1/U$ może utracić dokładność $o(W^{-2})$ przy wolnym wzroście $U$. Przy ograniczonej skali i dominacji końca $J\sim1/W$ jest pierwszym wyrazem, a koszt i $\Psi$ rozstrzygają zmianę względem dokładnego $J$. Jeśli współczynnik tej zmiany znika, samo $o(W^{-2})$ nie określa następnego niezerowego wyrazu. Przykład CLVIII z $2e^{-2}<\lambda<c_{\rm v}$ daje błąd pełnego niepoprawionego profilu rzędu $W^{-2}\gg W/T$. Nie wyklucza to lepszej reszty dla poprawionego profilu. Takiej reszty w całej klasie nie dowodzimy.

Dla dowolnego wiersza z przybliżeniem $P$ i **znaną** granicą $|E_r-P|\le e$ kładziemy
$$
 x=2r+\frac{2rP}{kT},\qquad d_e=\frac{2re}{kT},\qquad
 L=\lceil x-d_e\rceil,\quad U'=\lfloor x+d_e\rfloor .
$$
Wtedy $L\le m_f(r)\le U'$, liczba kandydatów to $\max(0,U'-L+1)\le\lfloor4re/(kT)\rfloor+1$. Wystarczy $e<kT/(4r)$ do jednoznaczności przy poprawnej osłonie. Dla $o(W^{-2})$ można dla każdego $\eta>0$ użyć $e=\eta/W^2$ od nieznanego rzędu, dla $O(W/T)$ trzeba dodatkowo znać stałą. Szerokości wynoszą odpowiednio $o(r/(TW^2))$ i $O(rW/T^2)$, a w CXCII $o(rH_r^2/T)$. To są przedziały asymptotyczne. Dla konkretnego $r$ nie mamy z nich certyfikowanej liczby kandydatów bez stałych i progu. Certyfikację skończoną omawia [CCIX](ALFA_CCIX.md).
