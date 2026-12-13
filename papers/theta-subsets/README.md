# Dowolne podzbiory składników theta

13 grudnia 2026 · Projekt Zrozumienie · **Nota do niezależnego audytu**

[Nota PDF](Nuttall_indeksy.pdf) · [Tekst źródłowy](Nuttall_indeksy.md) · [Interaktywna tabela HTML](Nuttall_wybor.html) · [Kod i certyfikaty ZIP](Nuttall_dowolne_indeksy.zip) · [Sumy kontrolne](SHA256SUMS)

## Wyniki

Dla rzędu 39 obliczenia przedziałowe i oszacowanie analityczne obejmują każdy niepusty podzbiór indeksów. Przy ustalonych dwóch najmniejszych indeksach o wagach 1 minimum pozostaje takie samo dla dowolnych niezależnych wag od 0 do 1 przy dalszych składnikach. Zmiana drugiego indeksu może zwiększyć minimum. Dla zbioru {2, 3, 4} potrzeba 22 całkowań, a dla {2, 4} potrzeba 24.

Dla rzędu 133 nowe certyfikaty obejmują pary zaczynające się od 2 z drugim indeksem od 14 oraz od 3 z drugim indeksem od 13. Nota podaje też wyniki dla pojedynczych składników i oszacowanie dla dużego pierwszego indeksu.

Wyniki dla konkretnych rzędów nie zależą od warunkowego dodatku asymptotycznego. Ogólna silna hipoteza pozostaje otwarta. Praca nie została sformalizowana w Lean.

## Jak odtworzyć obliczenia

Aby użyć tabeli, pobierz plik HTML i otwórz go lokalnie. Aby odtworzyć certyfikaty, rozpakuj ZIP i postępuj według zawartego w nim pliku `README.md`. Użyto Pythona 3.12.16 oraz `python-flint==0.9.0`.

```bash
cd Nuttall_dowolne_indeksy
sha256sum -c SHA256SUMS
python3 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
bash replay.sh > powtorka.log
grep '^OK' powtorka.log
python direct.py
```

Oczekiwane podsumowanie głównej weryfikacji to `OK 354 3444`. Bezpośredni test macierzy Hankela kończy się komunikatem `OK direct`. W archiwum są również dzienniki obu przebiegów.

## English

This Polish research note presents a computer-assisted classification for order 39 and selected families at order 133. The supplemental archive contains the verification code, interval covers, logs and reproduction instructions. The general conjecture remains open. Independent review is welcome.
