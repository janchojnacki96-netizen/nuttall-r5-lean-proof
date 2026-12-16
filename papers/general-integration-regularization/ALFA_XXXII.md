# Alfa XXXII · współczynnik 1 dla pojedynczej wagi

16 grudnia 2026 · [Stan G05–G07](STATUS.md) · [Łuk](ALFA_XXX.md) · [Pierwszy zakres](ALFA_XXXI.md) · [Granica dolna](ALFA_XXVII.md) · [Testy](check_alfa_xxx_xxxii.py)

**Twierdzenie XXXII.1 · projekt dowodu do niezależnego audytu.** Dla każdego ustalonego całkowitego $k\ge2$, $a_1,b_0>0$, $c\in\mathbb R$ i wielomianu rzeczywistego $P_1$ dodatniego na $[1,\infty)$ niech

$$
f(t)=e^{ct^k}P_1(e^{b_0t^k})\exp(-a_1e^{b_0t^k}).
$$

Wtedy dla minimum z [G00](README.md#g00) otrzymujemy

$$
\boxed{\displaystyle \lim_{r\to\infty}\frac{m_f(r)}r=1.} \tag{32.1}
$$

Dokładniej dla każdego ustalonego $0<\xi<1$ i wszystkich dostatecznie dużych całkowitych $r$ mamy

$$
r-K_f\frac{r}{\log\log r}\le m_f(r)\le\lceil(1+\xi)r\rceil. \tag{32.2}
$$

Dolna granica jest z [XXVII–XXVIII](ALFA_XXVII.md). Górna korzysta z kryterium Tody z XVIII, kontroli małych rozmiarów i ogona z XXV, obszaru przy $\lambda=1$ z XXVI oraz z lematu macierzowego XX.2 z uzupełnieniem XXIII. [XXX](ALFA_XXX.md) i [XXXI](ALFA_XXXI.md) dają geometrię i pierwszy zakres. Poniżej domykamy drugi zakres. Nie ma jeszcze niezależnej kontroli tych zależności ani formalizacji Lean. Sama zbieżność nie rozstrzyga znaku $r-m_f(r)$, nie daje równości $m_f(r)=r+O(1)$ ani efektywnego progu dla (32.2).

## 1. Przedłużenie w lewej półpłaszczyźnie

**Lemat XXXII.2.** Przy oznaczeniach [XXXI §1](ALFA_XXXI.md) nie istnieje ciąg zer $T_{p,m}(t)=0$ z $q\to\infty$, $\lambda_q=p/q\to\lambda\in(1,2)$ i $\varepsilon_q\to e>0$ skończonym.

W tym zakresie $1-\theta=1/(k L\varepsilon)\to0$ i na każdym ustalonym zwartym zbiorze w płaszczyźnie $x$ zachodzi

$$
z=L((\theta+(1-\theta)x)^k-1)=(x-1)/\varepsilon+O_K(1/L).
$$

W szczególności istnieje $C>0$ niezależne od zwartego $K\subset\{\Re x\le1\}$, takie że

$$
\sup_K|h|\le \exp(Cq)\qquad(q\ge q_0(K)). \tag{32.3}
$$

W istocie $\Re z\le o_K(1)$, a czynnik wielomianowy po normalizacji kosztuje $\exp(O_K(1))$. Na zwartych zbiorach bez ograniczenia na $\Re x$ mamy analogiczną osłonę z $C_K$. Przy $\varepsilon\to0$ nie mielibyśmy (32.3) na dowolnie dużych zwartych zbiorach po lewej.

Wybieramy

$$
\chi(x)=\frac{x}{x-1},\qquad
h\left(\frac{\zeta}{\zeta-1}\right)=\sum_{j\ge0}b_j\zeta^j,
\qquad
B(x)=\sum_{j=0}^{N-1}b_j\chi(x)^j,\quad N=\lceil B_*q\rceil . \tag{32.4}
$$

Stałą $B_*>4$ ustalimy niżej. Odwzorowanie $\chi$ wysyła półpłaszczyznę $\Re x<1/2$ na dysk jednostkowy i jest własną odwrotnością. $B$ ma jedyny możliwy biegun w $x=1$ i zgadza się z $h$ do stopnia $N-1$ w zerze, bo $\chi(0)=0$ i $\chi'(0)=-1$. Zatem (31.1) pozostaje dokładne. Nie zmieniamy żadnej wartości funkcji w prawej całce.

Mamy dwie osłony z tą samą stałą $C_1$ niezależną od wybranej stałej $B_*$ i od ustalonego zwartego zbioru $K$ w lewej domkniętej półpłaszczyźnie,

$$
\sup_{\Re x\le0}|B(x)|\le e^{C_1q},\qquad
|h(x)-B(x)|\le e^{C_1q}|\chi(x)|^N\quad(x\in K). \tag{32.5}
$$

Pierwsza dotyczy całej półpłaszczyzny. Próg w drugiej może zależeć od $K$, oba progi mogą zależeć od $B_*$. Istotnie $\sigma=\max_K|\chi|<1$. Po ustaleniu $B_*,K$ wybieramy stałe $\sigma<\rho<1$ tak bliskie 1, by $-B_*\log\rho<1$. Obraz $|\zeta|=\rho$ leży w zwartym podzbiorze $\Re x<1/2$. Z Cauchy'ego i (32.3) mamy $|b_j|\le e^{Cq}\rho^{-j}$. Suma do $N-1$ na $|\chi|\le1$ kosztuje najwyżej $N e^{Cq}\rho^{-N}$, a reszta na $K$ co najwyżej $e^{Cq}\rho^{-N}|\chi|^N/(1-\sigma/\rho)$. Można wziąć $C_1=C+3$.

## 2. Kontynuacja transformaty i wysokie części wyjść

Piszmy $w=|w|e^{i\psi}$, $|\psi|<\pi$ oraz $\eta=-e^{-i\psi/2}$. Dla pierwszej całki w $\mathcal L$ z XXXI stosujemy promień $x=\eta t'$ od $t'=\infty$ do zera. Mamy

$$
\Re\eta=-\cos(\psi/2)<0,\qquad
\Re(w\eta)=-|w|\cos(\psi/2).
$$

Jest to analityczne przedłużenie lewej całki na płaszczyznę rozciętą po ujemnej półosi. Lokalnie można ustalić kierunek promienia dla wszystkich pobliskich $w$. Pomiędzy bliskimi dopuszczalnymi kierunkami łuk w nieskończoności znika przez spadek wykładniczy i ograniczoność $B$. Dla $\Re w>0$ obrót od ujemnej półosi jest dozwolony z tego samego powodu. Biegun w $x=1$ pozostaje poza każdym takim sektorem. Po obrocie nadal całkujemy **tę samą** funkcję $B$ z (32.4) dla wszystkich $w$.

Dla ustalonego $q$ na łącznikach między pionem a wyjściami mamy $\Re w\le c_0$, $|\arg w|\le\psi_*<\pi$. Po $N+1$ całkowaniach przez części na obróconym promieniu i na prawej półosi pierwsze $N$ wyrazów w zerze się znosi. Wkład pozostały jest $O_{q,c_0}(|w|^{-N-1})$. Na lewym promieniu pochodne funkcji wymiernej są ograniczone przy ustalonym $q$ jednostajnie w tym sektorze. Na prawej półosi pochodne mają całkowalną majorantę z wagą $e^{q c_0 x}$. Argument z końca XXXI §4 pozwala więc przenieść wszystkie momenty na dokładny łuk i nieskończone proste wyjścia z XXX.

Dla $|w|\ge V$ na tych wyjściach mamy $\Re w\le-c_2 |w|$ i $\cos(\psi/2)\ge c_2>0$ po ustaleniu dostatecznie dużego $V$. Chcemy wybrać $V$ **przed** ostatecznym $B_*$. Dzielimy lewy promień w $t'=1$. Na części dalszej (32.5) daje wkład co najwyżej $e^{C_1q-c_2 q |w|}/(c_2 q|w|)$. Na części bliższej zastępujemy $B$ przez $h$. Ponieważ $|\chi(\eta t')|\le t'$ dla $0\le t'\le1$, rozcięcie w $t'=|w|^{-1/2}$ daje błąd co najwyżej

$$
e^{C_1 q}\big(|w|^{-N/2}+\exp(-c_2 q\sqrt{|w|})\big). \tag{32.6}
$$

Teraz od $\eta$ do 1 korzystamy z dokładnego $h$ i deformujemy drogę przez zero na odcinek prosty. W obu końcach, a więc na całym odcinku, $\Re(wx)\le-c_2 |w|$. Przez (32.3) koszt jest co najwyżej $2\exp(Cq-c_2q|w|)$. Od 1 do nieskończoności wystarcza rzeczywista całkowalność z XXXI §1. Z (30.7) i (32.6), przy $B_*\ge 8$, wybieramy $V$ tak duże, by po normalizacji z (31.3) całość była ograniczona przez $\exp(-c_3q(1+\log|w|))$. Istotnie $2(\lambda_q-1)<2$ od pewnego miejsca oraz $N/(2q)\ge4$. Zwiększanie ustalonego $B_*$ nie zmienia $C_1$. To uzasadnia kolejność wyborów.

## 3. Część skończona i siodło

Ustalamy teraz zwarte otoczenie części skończonej do promienia $V$ poza zerem i ujemną półosią, zawierające dokładne drogi dla dużego $q$. Mamy tam $|w|\cos(\psi/2)\ge c_4>0$. Piszmy

$$
E_q^0(w)=\Re\big(w+\varepsilon(w H_L(z_0)-e^{z_0})\big).
$$

Wielkość ta jest ograniczona na tym zbiorze. Ustalamy $B_0>2+\sup |E_q^0|$ dla dużych $q$. Część lewego promienia od $t'=D$ do nieskończoności ma koszt $O(e^{-B_0q})$ przez (32.5), gdy $c_4 D>C_1+B_0+1$. Teraz $D$ jest stałe. Na odcinku $0\le t'\le D$ mamy $|\chi(\eta t')|\le D/\sqrt{1+D^2}<1$. Wybieramy $B_*\ge8$ dostatecznie duże, by (32.5) pozwalało zastąpić tam $B$ przez $h$ z kosztem $O(e^{-B_0q})$. Taki dobór nie narusza §2.

Po tej zamianie dokładną całkę z $h$ od $\eta D$ przez zero w prawo można deformować do początku (31.4). W górnej połowie przyjmujemy $S$ duże i **stałe**, $l=\tan(\psi/2)$, a lewy koniec siodłowej drogi ma współrzędną

$$
x_-=1+\varepsilon H_L(z_0-(1-il)S)
=1+\varepsilon z_0-\varepsilon(1-il)S+o(1).
$$

Stąd $\Re x_-<0$ oraz $\Re(w x_-)\le-B_0-C-1$ dla dostatecznie dużego $S$, ponieważ $\varepsilon\to e>0$ i $\Re(w(1-il))=|w|$. Przy $\eta D$ ta druga nierówność wynika z wyboru $D$. Na odcinku od $\eta D$ do $x_-$ działa (32.3), zatem koszt połączenia jest $O(e^{-B_0q})$. Wszystkie odcinki są zawarte we wspólnym zwartym podzbiorze $\Re x\le0$. W dolnej połowie korzystamy z odbicia. Z [XXXI §2](ALFA_XXXI.md) dostajemy (31.2) z jednostajnym błędem na całym rozważanym otoczeniu. Zależność pomocniczych dróg od $\arg w$ nie zmienia holomorficzności pierwotnej transformaty.

Wybieramy krótkie stałe wyjścia przy głównym łuku. Na reszcie części skończonej do $V$ mamy $D_q+E_q^0=\Re\varphi_q\le-c_5$ przez (30.6). To wraz z §2 daje (31.3). Zastosowanie XXXI §1 kończy dowód lematu XXXII.2.

## 4. Od wykluczenia zer do wzrostu minimum

Niech $0<\xi<1$ będzie ustalone, $m=\lceil(1+\xi)r\rceil$, $q=m/2$. Wykażemy ścisłą dodatniość $T_{p,m}(t)$ dla wszystkich $p\le r$, $t\ge0$ i dostatecznie dużych $r$. Gdyby to zawodziło dla ciągu $r\to\infty$, moglibyśmy wybrać na nim punkty zerowe. Istotnie [XVIII §2](ALFA_XVIII.md) z podstawieniami [XXV §3](ALFA_XXV.md) daje ścisłe znaki dla $a_1\exp(b_0t^k)\ge C_0 r$ i ciągłość obowiązuje na całej półosi. Ten sam argument obejmuje małe rozmiary $p/m\le\eta$. Po wybraniu podciągu pozostaje więc

$$
\lambda_q\to\lambda\in[2\eta,2/(1+\xi)],\qquad
\varepsilon_q\to e\in[0,E].
$$

Górna granica na $\varepsilon_q$ wynika z $a_1\exp(b_0t^k)\ge q\varepsilon_q\exp(-1/\varepsilon_q)$ oraz $q\asymp r$. Są trzy możliwości.

- Przy $\lambda\le1$ wystarcza już wynik pomocniczy [XXVI §1](ALFA_XXVI.md) o ścisłych znakach dla $p\le(1+\delta_f)q$ przy dowolnym dostatecznie dużym całkowitym $m$. Używamy właśnie tej wersji, bo sama górna granica na minimum nie wyklucza zera wrońskianu.
- Przy $1<\lambda<2$ i $e=0$ stosujemy XXXI.1.
- Przy $1<\lambda<2$ i $e>0$ stosujemy XXXII.2.

Wszystkie podciągi zer zostały wykluczone. Przez dwa zastosowania kryterium wrońskianowego z [XXI §1](ALFA_XXI.md) dostajemy $SR_r(g_m)$. To daje prawą stronę (32.2). Lewa wynika z [XXVII (27.1)](ALFA_XXVII.md). Najpierw wysyłamy $r$ do nieskończoności przy ustalonym $\xi$. Następnie bierzemy kres dolny po $\xi>0$. Dostajemy (32.1).

**Przykład.** Niech $f_1(t)=\exp(-\exp(t^2))$ oraz $f_2(t)=f_1(t)+b\exp(-4\exp(t^2))$ z ustalonym $b>0$. Z (32.1) i projektu dowodu XXV.1 wynika

$$
\lim_{r\to\infty}\frac{m_{f_2}(r)-m_{f_1}(r)}r=1,\qquad
\lim_{r\to\infty}\frac{m_{f_2}(r)}{m_{f_1}(r)}=2. \tag{32.7}
$$

To precyzuje nierówność z XXVI §4. Dla $b=0$ funkcje są identyczne. Nie zamieniamy granic $b\downarrow0$ i $r\to\infty$. Analogiczne porównanie pierwszego składnika theta z parą lub pełną theta przy ustalonym całkowitym $k\ge2$ korzysta z osobnych założeń XXV.1 dla funkcji wieloskładnikowej.

**Najbliższa granica metody.** Dla jednej wagi mamy $\Delta_f(r)=r-m_f(r)=o(r)$ i jednostronną osłonę z (32.2). Przy $\lambda\uparrow2$ i $e=0$ jednocześnie $b=\Im A\to0$, $\arg A\to\pi$ i zapas $-2d\log d\to0$. Trzeba kontrolować te trzy efekty równocześnie, aby wstawić $\xi=\xi(r)\to0$ do samego dowodu. Dla niecałkowitego $k$ brakuje analityczności w zerze, a przy wielu wagach (31.2) wymagałoby oszacowania ich sumy po lewej od osi. Tezy (32.1) nie przenosimy na te klasy.
