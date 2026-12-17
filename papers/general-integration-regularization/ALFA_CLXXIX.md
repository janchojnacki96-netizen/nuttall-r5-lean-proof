# Alfa CLXXIX · dodatni brzeg i warunek trwałego styku

17 grudnia 2026 · A · [Bloki](ALFA_CLXXVII.md) · [Próg końcowy](ALFA_LXXXIX.md) · [Karty](ALFA_XC.md)

**Projekt rozszerzenia.** Przyjmijmy nieskończony szereg z CLXXVII, $k<k_c$, $M_{\rm bl}\to B_k>0$. Na dowolnym dalszym podciągu wybieramy graniczny zbiór par $(\xi_B,kTD_B/(2r))$ w $[0,1]\times[0,2\pi]$, dołączając $(0,0)$. Istnienie po przejściu do podciągu wynika ze zwartości jak w CXLIV. Oznaczamy go $K$. Nie trzeba kontrolować większych kosztów, bo $v_x R_k(x)\le\pi/2$ i (77.2). Dla dodatnich małych czasów piszemy
$$
 h=1-\theta,\qquad C_e(\theta)=P(1-k)-1/h,\qquad
 D(x,\theta)=G(x,C_e(\theta),\theta).
$$
Ograniczamy $0<x\le x_{\max}<1$ jak w XCIII, z zapasem przy prawym końcu, i bierzemy $\theta<(1-x_{\max})^{1/k}$. Dalsze położenia nie konkurują przez $R_k(1)=0$ i (77.2). Wystarcza następujący warunek na każdą taką granicę.

- Nie ma przedziału $(0,\epsilon)$, na którym jednocześnie $D(x,\theta)\le b$ dla wszystkich rozważanych $(x,b)\in K$, $x>0$, i dla każdego czasu istnieje dodatnie $x$ z równością.

Wówczas $E_r\to B_k$. Warunek zachodzi w szczególności, gdy rzut rozważanej części $K$ na oś położeń nie zawiera przedziału dodatniej długości. Poniżej podajemy argument, który rozdziela brak zapasu od rzeczywistego remisu.

## 1. Kiedy wnętrze wygrywa

Jeśli w dowolnie małych czasach istnieje $D(x,\theta)>b$, to próg $B(x,b,\theta)$ przewyższa $C_e(\theta)$. Dla każdego takiego czasu zachowujemy tę nierówność z dodatnim zapasem na pewnym otwartym przedziale. W tym przedziale położenia maksymalne są oddzielone od 0 przez (89.4) dla kosztu 0 i monotoniczność po koszcie. Otoczenie 1 już usunęliśmy. Obie nierówności (44.2) są ścisłe, gdyż $C>C_e$ i $C_e>0$.

Teraz stosujemy CLI na tej zwartej karcie z CLXXVII §§2–3. Sprawdzamy dwie zmiany. W CXLVIII do $F'''<0$ potrzebujemy $C\ge0$ i $h$ blisko 1, nie $C>B_k$. Można wybrać ten zakres przed oddzieleniem lewego końca, gdyż (148.2) jest ścisłe również przy $y=0$ i $x_{\max}<1$. W CXLIX argument z pochodną działa na dowolnym takim otwartym przedziale. Wybieramy czas dobry dla obu lematów. W LXXIX §2 i na zamrożonych drogach wystarcza (44.2) z zapasem na otoczeniu tego czasu. Ograniczony poziom $C$ może być mniejszy od $B_k$. Dla ustalonego $0<6\eta<B_k$ bierzemy czas tak mały, żeby $C_e>B_k-\eta$, oraz $q=\lfloor r+(B_k-3\eta)r/(kT)\rfloor$. Zapas na zaokrąglenie w CXXV nadal wynosi co najmniej stałą razy $\eta r/T$. Parametr obniżenia w CXLV wybieramy po ustaleniu czasu, mniejszy od zapasu nad $C_e$. Otrzymujemy $\liminf E_r\ge B_k-3\eta$.

## 2. Kiedy wygrywa sam koniec

W przeciwnym razie w pewnym przedziale wszystkich małych czasów $D\le b$. Przy podanym warunku znajdujemy $\theta_j\downarrow0$ ze ścisłą nierównością dla wszystkich dodatnich położeń. Dla każdej ustalonej małej $\rho_j\downarrow0$ mamy jednostajny ubytek na $[\rho_j/2,x_{\max}]$ na pewnym otwartym przedziale wokół $\theta_j$, który zawężamy do $(\theta_j/2,2\theta_j)$. Oznaczmy zapas w skali działania przez $\delta_j>0$, zmniejszając go także do zapasu na prawym odrzuconym końcu. Dla ustalonego $j$ i dużych rzędów ten zapas z czynnikiem $1/2$ utrzymuje się dla skończonych list przez zwartość i (79.2), przy $C\ge C_e(\theta)-o(1)$.

Stosujemy wybór schodkowy, zwiększając $j$ tak wolno, by jednocześnie zachodziły poniższe własności.

1. W pobliżu $\rho_j$ wybieramy cięcie CLXXVI między $\rho_j$ i $2\rho_j$. Wszystkie bloki na prawo kontrolujemy przy stałym $j$ przez (176.4) na zwartej części i pierwotne osłony XC §1 poza nią. W XC §1 do części początkowej można wziąć nawet mniej niż ustalone $\rho\log q$ wag w skali logarytmu. Dla ogona zaczynającego się przy $\rho_j$ dobieramy własny $U_+<1$ z $1-(\theta+(1-\theta)U_+)^k<\rho_j/3$. Droga dla tej części jest osobna. Wystarcza $\theta$ małe, by na lewym końcu $S=hC$ było oddzielone od 0. Na prawym końcu działa duży iloczyn. Stałe wewnętrzne mogą zależeć od $j$. Przy przejściu schodkowym łączna wariacja tej części jest mniejsza od $q^{-j}$, ponieważ przy ustalonym $j$ ubytek jest rzędu $\delta_j q/\log q$ i błędy są $o_j(q/\log q)$.
2. Na lewo od cięcia liczność wynosi co najwyżej $\exp(O(\rho_j T)+O(1))=q^{o(1)}$ przez XXXV. **Tylko tu** grupujemy od nowa przez XCI przy odstępie $1/r$ w logarytmie. Nie potrzebujemy porównania kosztów obu podziałów. Bierzemy $q$ z §1. Własny próg dowolnej ustalonej dalszej wagi jest $C_e(\theta)+o(1)$ przez (89.3), jednostajnie na przedziale. Jej grupa ostatecznie jest jednoelementowa. Ten błąd można uczynić mniejszym od wymaganego ułamka $\delta_j$ przed zwiększeniem $j$. Maksimum progów na lewo wynosi $C_e(\theta)+o(1)$, przez (89.4)–(89.5) i nieujemność kosztów. Dla osłony części prawej potrzebna jest tylko dolna strona tego porównania.
3. Długość przedziału czasu i jego odległość od 0 mogą być utrzymywane powyżej $q^{-1/j}$ po zwiększeniu progów. Zatem (89.6) pozwala na wybór XCII z całym oknem. Jak w XCIII §2 zwycięskie $u_*\to\infty$ przez porównanie dwóch ustalonych wag. Ponieważ $\theta\to0$, $x_*\to0$, $C_*\to B_k$, działają (89.7), XC §§2–5 i (93.3)–(93.4). W szczególności nie wymagamy ich jednostajności przy ustalonym czasie dodatnim. Przy wyborze progów w punkcie 1 uwzględniamy także zmianę $C$ wskutek zaokrąglenia $p$ oraz ruchu w oknach, mniejszą od ustalonego zapasu dla każdego $j$.

Tak wybieramy $p\le r$ i dwa czasy, w których testy mają przeciwne znaki. Uzyskujemy tę samą granicę dolną co w §1. Zmniejszamy $\eta$ i używamy (177.1).

## 3. Co musiałoby pozostać

W trwałym styku $D=b$ musi zachodzić $D_\theta=0$ przy stałym $x$. Z (148.1) wynika
$$
 F(v)+v=0,\qquad
 F(v)=l^3(\alpha-P(1-hy)^{1-k})-P(1-k)h y l^2,\quad y=\tanh v.
$$
Różnica $F+v$ ma w 0 wartość i pochodną 0, drugą pochodną $Pk(1-k)h^2>0$. Trzecia pochodna jest ujemna jak w §1. Stąd istnieje najwyżej jeden dodatni pierwiastek, a jeśli istnieje, jego pochodna jest ujemna. Rzeczywiście druga pochodna maleje ściśle, więc pierwsza po początkowym wzroście może tylko maleć. Pierwiastek zależy lokalnie analitycznie od czasu. Wyznacza jedno $x=1-(1-h\tanh v)^k$. Nie może ono być stałe na otwartym przedziale, bo przy stałym $x>0$ funkcja $D(x,\theta)$ nie jest stała. Jej przedłużenie do $\theta\uparrow (1-x)^{1/k}$ dąży do $-\infty$ przez składnik $-P l Z^{1-k}/h$, przy co najwyżej logarytmicznym wzroście $v$. Trwały styk wymaga zatem w $K$ całego łuku $(x(\theta),D(x(\theta),\theta))$, którego rzut zawiera przedział.

**Otwarte.** Ten argument nie rozstrzyga współistnienia takiego łuku z końcem w pełnej klasie (176.1). Dla klas XCIII pozostaje niezależny dowód dodatniego brzegu. Nie twierdzimy, że brak powyższego warunku implikuje fałszywość wzoru.
