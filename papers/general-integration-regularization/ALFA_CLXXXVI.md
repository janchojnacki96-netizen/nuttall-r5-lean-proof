# Alfa CLXXXVI · maksimum normy przy załamaniu ograniczenia

17 grudnia 2026 · A · [Trwały styk](ALFA_CLXXIX.md) · [Dwa przedziały](ALFA_CLXXXVII.md)

**Lemat.** Pracujemy na ustalonym otwartym dysku $D$ o środku $w_0$. Norma oznacza normę funkcjonału na ograniczonych funkcjach holomorficznych z normą supremum. Niech $R\to\infty$ i niech
$$
 I(z,p)(g)=\int g(w)\exp F(z,p,w)\,d\nu
$$
będzie rodziną holomorficzną na otoczeniu potrzebnych parametrów z jedną miarą dla danego $R$. Rzeczywista funkcja $P$ na odcinku długości stałej jest ograniczeniem od góry dla parametru $p$. Na tym odcinku zakładamy $\|I(z,P(z))\|\le M$, przy $M$ ograniczonym i oddzielonym od zera. W punkcie wewnętrznym $s$ z ustalonym zapasem do końców niech $P_s$ będzie funkcją afiniczną z $P_s(s)=P(s)$ i
$$
 |P(s+t)-P_s(s+t)|\le R(\eta_R|t|+C t^2),\qquad \eta_R\log R\to0.
\tag{186.1}
$$
Na rzeczywistych odcinkach między obiema wartościami zakładamy $|F_p|\le C$ na $D$. Przy pewnym rzeczywistym $\omega$ definiujemy
$$
 L(t)=e^{-iR\omega t}I(s+t,P_s(s+t)).
$$
Dla każdego dostatecznie małego stałego $a>0$ niech
$$
 \limsup R^{-1}\log\sup_{|t|\le a}\|L(t)\|\le a\,\epsilon(a),
 \qquad \epsilon(a)\to0 .
\tag{186.2}
$$
Wtedy dla każdego stałego $A>0$ mamy $\sup_{|t|\le A/R}\|L(t)\|\le M(1+o(1))$. Ponadto przy $r_R\to0$, $Rr_R\to\infty$, na dysku $|t|\le r_R$ mamy $\log^+\|L(t)\|=o(Rr_R)$.

## 1. Osłona poza osią

Na rzeczywistej średnicy $\log(\|L(t)\|/M)\le CR(\eta_R|t|+Ct^2)$ przez mnożnik różnicowy wykładników. Na górnym półdysku promienia $a$ stosujemy do logarytmu modułu $L(t)(g)/M$, $\|g\|_\infty\le1$, majorantę z CXX §2 na półokręgu i całkę Poissona półpłaszczyzny z nieujemnej osłony średnicy, przedłużonej zerem. Dla $t=x+iy$, $|t|\le a/2$, dostajemy
$$
 \log\frac{\|L(t)\|}{M}\le C_1R\left[
 (\epsilon(a)+a)|y|+\eta_R\left(|x|+|y|\log\frac{3a}{|y|}\right)
 +x^2+a|y|\right].
\tag{186.3}
$$
Wystarczy użyć $|u|\le |x|+|u-x|$, $u^2\le2x^2+2(u-x)^2$ w całce na $[-a,a]$. Przy ustalonym $a$ składnik $a$ pochłania błąd granicy górnej. Przy $y=0$ stosujemy ciągłość. Dolny półdysk działa identycznie. Podstawiamy najpierw $A/R$, a osobno $r_R$ jako promień, korzystając z monotoniczności $y\log(3a/y)$ dla małych $y>0$. Po granicy po $R$ bierzemy $a\downarrow0$. W pierwszym przypadku ważny jest czynnik $\eta_R\log R$, w drugim wystarcza to samo założenie.

## 2. Kiedy norma wyznacza masę

Załóżmy dodatkowo, że
$$
 b_R(w)=R^{-1}\partial_t F(s+t,P_s(s+t),w)|_{t=0}-i\omega
$$
ma $b_R(w_0)=o(1)$ i iloraz różnicowy względem $w_0$ oddzielony od 0 na $D$ jak w CXX. Wówczas
$$
 L(0)(g)=L(0)(1)g(w_0)+o(1)\|g\|_\infty .\tag{186.4}
$$
Istotnie $h=(g-g(w_0))/(b_R-b_R(w_0))$ ma normę $\le C_2\|g\|_\infty$ przez zasadę maksimum. Błąd wynosi $R^{-1}L'(0)(h)-b_R(w_0)L(0)(h)$. Z osłony Cauchy'ego na $A/R$ granica górna normy błędu jest $\le C_2\limsup M/A$. Wysyłamy $A$ do nieskończoności. W szczególności gdy $\|L(0)\|=M$, mamy $|L(0)(1)|=M+o(1)$.

## 3. Zmiana wysokości

Jeżeli $0<c\le\Re F_p\le C$ na $D$ po drodze rzeczywistej, dla $p_2\ge p_1$ zachodzi
$$
 e^{c(p_2-p_1)}\|I(z,p_1)\|\le\|I(z,p_2)\|
 \le e^{C(p_2-p_1)}\|I(z,p_1)\|.\tag{186.5}
$$
Stosujemy mnożnik do testu w obu kierunkach. Jest to powód wyboru normy całego funkcjonału. Moduł samej całki nie musi być monotoniczny. Ciągłość normy wynika z ciągłości mnożnika w normie na dysku. Praktyczne zastosowanie polega na obniżaniu całego wykresu $P$ o stałą, aż jego maksimum normy przyjmie zadaną wartość.
