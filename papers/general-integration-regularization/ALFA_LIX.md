# Alfa LIX · równanie dla minimum i wolna zbieżność przy kwadracie

17 grudnia 2026 · [Punkt 1](STATUS.md) · [Dwa siodła](ALFA_LVII.md) · [Wzór główny](ALFA_LVIII.md) · [Testy](check_alfa_lvi_lviii.py)

**Dalszy projekt do audytu.** Dla $f(t)=e^{-e^{t^2}}$ zakładamy argumenty [LVI](ALFA_LVI.md)–[LVIII](ALFA_LVIII.md). Piszmy $D=\log r$, $B_r=\log D$, $H_c=8\log2$. Niech $q_*(r)$ będzie lokalnym rozwiązaniem
$$
 \Re F_*(r/q,0)=0,\qquad hB/\varepsilon\to H_c .
\tag{59.1}
$$
Używamy **dokładnego** potencjału z XXXIX i wartości siodłowej w LVII. Zależność od $q$ jest również w $L$ przez $e^L=q/(2L)$ przy $\theta=0$. Wtedy
$$
 \boxed{m_f(r)=2q_*(r)+O(D/B_r).}
\tag{59.2}
$$
Przybliżenie jawne, znacznie mniej dokładne niż (59.2), ma postać
$$
 m_f(r)=r-\frac{r}{2D}+
 \frac{H_c\,r}{4D\big(B_r+\log B_r+1+\log(16/H_c)+o(1)\big)} .
\tag{59.3}
$$
Wzory dotyczą dostatecznie dużych rzędów. Rachunek modelowy poniżej pokazuje, dlaczego dopasowanie współczynnika przez małe rzędy może być mylące.

## 1. Próg ciągły

Przy $p=r$, $\theta=0$ i $hB/\varepsilon$ w małym stałym otoczeniu $H_c$ mamy
$$
 q\frac{d}{dq}\Re F_*(r/q,0)=-(2+o(1))B.
\tag{59.4}
$$
Istotnie człon z $\lambda=r/q$ daje $-\lambda(B+O(\log B))$ przez (57.4). Przy stałej $\lambda$ można zmieniać $\log q$ w zespolonym dysku o małym stałym promieniu. Wtedy $L$ zmienia się o $O(1)$, a $\varepsilon$ o $O(\varepsilon^2)=o(h)$. Ten sam argument kontrakcji co w LVII §4 daje $P(w)=2+2\log(w/2)+O(\varepsilon B)$ w dysku przy 2, $w_*=2+O(\varepsilon)$, $x_*=-1+O(\varepsilon)$, $F_*=O(\varepsilon B)$. Z Cauchy'ego taka sama osłona obowiązuje dla pochodnej po $\log q$ przy stałym $\lambda$. Nie różniczkujemy symbolu $o(1)$ z (57.2).

Dwie wartości po przeciwnych stronach progu wyznacza (58.2) z dwoma stałymi $H$ obejmującymi $H_c$, przez (57.2). Pomiędzy nimi działa (59.4). W tym przedziale $hB/\varepsilon$ rośnie, bo $q\,dh/dq=\lambda+O(\varepsilon^2)$, a zmiana $B/\varepsilon$ po $\log q$ jest $O(B)$ na jednostkę. Otrzymujemy zatem jednoznaczność lokalną i warunek (59.1).

## 2. Dolna granica

Bierzemy $m=\lfloor2q_*-M D/B_r\rfloor$ oraz $r-ND/B_r\le p\le r$. Tu $N$ jest dużą stałą, $M$ jeszcze większą. W całym zakresie (56.1) ma $H=H_c$. Przy $\theta=0$ z (59.4) i (57.4) mamy
$$
 (M-N+o(1))D\le q\Re F_*\le (M+o(1))D.
$$
Zatem (58.4) ma rozwiązanie $\theta(p)\asymp D/q$ dla $M>N+2$, gdyż $\log A_r=O(B)$, co wynika z dowodu (58.3). W (58.3) zachowujemy to samo $q$ w całym argumencie. Teraz (58.5) daje całkowitą zmianę fazy $(\pi/4+o(1))N$ w przedziale rozmiarów. Dla $N=16$ to wystarcza do znalezienia parzystego $p$ z błędem fazy $o(1)$ po pominięciu końcowych niepełnych kroków. Argument dwóch czasów z LVIII §3 daje $m_f(r)>m$.

## 3. Górna granica

Bierzemy $m=\lceil2q_*+M D/B_r\rceil$. Przy $p=r$ i $\theta=0$ mamy $q\Re F_*=-(M+o(1))D$. Jak w XLV §4 wykluczamy ciąg zer. Po poprzednich redukcjach pozostaje $h=o(\varepsilon)$ i $hB/\varepsilon$ o granicy co najmniej $H_c$. W istocie $h$ rośnie przy zmniejszeniu $p$, a przy wzroście $\theta$ wzrasta $\varepsilon$. Gdy $h=o(\varepsilon)$ i $\lambda>2$, pochodna $B(2-(\lambda-2)/\varepsilon)$ po $\log\varepsilon$ wynosi $-h/\varepsilon+B(\lambda-2)/\varepsilon>0$. Nieskończoną granicę obsługuje XLV, a większą skończoną LVI §5. Pozostaje granica $H_c$.

Gdy $\theta/\varepsilon$ jest ograniczone, (57.4) stosuje się od $(r,0)$ do $(p,\theta)$ z tym samym $q$ (kolejno zmniejszamy rozmiar, potem zwiększamy czas). Wzdłuż tej drogi nadal $hB/\varepsilon\to H_c$. Zatem $q\Re F_*\le-(M+o(1))D$. W dowodzie LVII §§2–3 kwadratowe osłony w oknach dają wariację $O(q^{-1/2}e^{q\Re F_*})$ tamże, a poza nimi malejącą szybciej od każdej potęgi $q^{-1}$. Do tej wersji z samą górną granicą nie trzeba dolnego ograniczenia na $q\Re F_*$. Z jądrem $q^{o(1)}$ to wystarcza do odwracalności.

Gdy $\theta/\varepsilon\to\infty$ i $\theta\to0$, w (56.2) wybieramy $r_0$ bez zmiany. Dla $|\psi|\le\delta$ mamy
$$
 \Re(\theta+(1-\theta)x_b)^2\le 1-c\theta+O(\varepsilon)
$$
przez $\cos\psi\ge1/2$ i $\cos(2\psi)\le1$. Koszt $q^{-1}\log|\mathfrak h(x_b)|$ jest z góry $o(\varepsilon)$. W (56.4) zyskujemy więc $(2-o(1))\varepsilon$ i mamy ścisły spadek przez (56.5), łącznie z $z=1$. Na reszcie działa LVI §4. To zamyka porównanie w (59.2) przy tych samych założeniach macierzowych co w LVIII.

## 4. Kolejny wyraz w logarytmie modułu

Przy $\theta=O(\varepsilon)$, $h B/\varepsilon\to H\in(0,\infty)$ blisko $H_c$ dostajemy dokładniej niż w (57.2)
$$
 \Re F_*=\varepsilon H_c-4\theta-h(1+\log(8/h))+o(h).
\tag{59.5}
$$
Wystarczy policzyć $E_0(2)$ z XLV z błędem $o(h)$, gdyż $O(\varepsilon^2 B)=o(h)$ w LVII §1. Z (45.3) w końcu mamy $-2h+o(h)$. Zmienną w (45.4) oznaczmy $s=w/R$, $s_A=e^{i\alpha}$, $d=-a/R$. Całkujemy od $s_A$ po łuku jednostkowym do 1 i krótkim odcinku do $2/R$. Są to wzory na prawym arkuszu w sektorze z XXXIX §2. Ostatni odcinek kosztuje $O(\varepsilon^2 B)$ przez (39.8) przy 2. Dla pierwszego członu kładziemy
$$
 I(d)=\Re\int_{s_A}^1 2(\sqrt{1+2ds+s^2}-s-d)\,\frac{ds}{s}.
$$
Mamy $I(1-)=0$ przez zbieżność ograniczoną. Różniczkując przy $d<1$ z $\alpha'=1/\sqrt{1-d^2}$ otrzymujemy
$$
 I'(d)=2\log\frac{1+d+\sqrt{2+2d}}{\sqrt{1-d^2}}-2
       =\log\frac8{1-d}-2+O(1-d).
$$
Wyraz $-2$ pochodzi od dolnej granicy. Pochodna pod całką ma całkowalną osobliwość odwrotnie pierwiastkową i funkcję pierwotną $2\log(s+d+\sqrt{1+2ds+s^2})-2\log s$. Z (39.2) z resztami jak w LVII §4 mamy $1-d=h+O(\varepsilon^2 B)$. Zatem
$$
 I(d)=-h(\log(8/h)-1)+o(h).
$$
Pozostałe jawne człony w (45.4) po całkowaniu dają $\varepsilon H_c+o(h)$. Aby uściślić błąd z (45.6), na łuku $|1+s|\le\sqrt b$ wystarcza długość $O(\sqrt b)$ i całkowalny logarytm z kosztem $O(\sqrt b(1+|\log b|))$ po wyłączeniu $\varepsilon$. Na reszcie pierwiastek różni się od $1+s$ o $O(b^2/|1+s|)$, więc błąd w logarytmie wynosi $O(b)$. Zmiana $R$ na 2 kosztuje $O(\varepsilon B)$ w ilorazie przez $\varepsilon$. Wszystkie trzy błędy są $o(1/B)$. Po złożeniu z $-2h$ dostajemy (59.5).

W (59.1) kładziemy $y=H_c\varepsilon/h$. Przez (59.5) mamy $y=B+\log y+1+\log(8/H_c)+o(1)$. Stąd $y=B+\log B+1+\log(8/H_c)+o(1)$. Ponieważ $B=B_r+\log2+o(1)$ oraz $2q_*=r/(1+\varepsilon-h/2)$, dostajemy (59.3). Koszt $O(r B_r/D^2)$ zastąpienia $\varepsilon$ przez $1/(2D)$ oraz błąd w (59.2) są $o(r/(D B_r^2))$.

**Kontrola ograniczeń.** W [modelu](check_alfa_lvi_lviii.py) z potencjałem (30.1), $H=5.4$, $\theta=\varepsilon/30$ błąd pierwszego przybliżenia dla $\Re F_*/\varepsilon$ wynosi jeszcze około $0.390$ przy $B=80$. Po uwzględnieniu poprawki w (59.5) w tym samym modelu spada poniżej $10^{-29}$. To porównanie modelowe dla bardzo małego parametru. Nie wyznacza rzeczywistego minimum w żadnym skończonym rzędzie i nie weryfikuje pełnego potencjału z XXXIX. Szczególnej recenzji wymagają (59.4), ruch dolnego końca w $I'(d)$ i jednostajność argumentu §3.
