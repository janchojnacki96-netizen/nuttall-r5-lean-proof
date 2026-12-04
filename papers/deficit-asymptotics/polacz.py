import fitz
out=fitz.open()
toc=[]
labels=[]
for name,title,pre in [('Tempo','II. Dokładne tempo i ograniczenie z drugiej strony','II-'),('Dowod_deficytu','I. Dolne ograniczenie deficytu','I-')]:
    doc=fitz.open(name+'.pdf')
    off=len(out)
    out.insert_pdf(doc,links=False)
    labels.append(dict(startpage=off,prefix=pre,style='D',firstpagenum=1))
    toc.append([1,title,off+1])
    toc.extend([[k+1,t,p+off] for k,t,p in doc.get_toc()])
    for i,page in enumerate(doc):
        dest=out[i+off]
        for l in page.get_links():
            if 'uri' in l:
                dest.insert_link(dict(kind=fitz.LINK_URI,uri=l['uri'],**{'from':l['from']}))
            elif 'page' in l:
                dest.insert_link(dict(kind=fitz.LINK_GOTO,page=l['page']+off,to=l['to'],**{'from':l['from']}))
            else:raise ValueError(l)
out.set_toc(toc,collapse=1)
out.set_page_labels(labels)
out.set_metadata({'title':'Tempo zbieżności m(r)/r do 2. Obie części argumentu do recenzji'})
out.save('Tempo_Nuttalla.pdf',garbage=4,deflate=True)
d=fitz.open('Tempo_Nuttalla.pdf')
assert all(0<=l['page']<len(d) for p in d for l in p.get_links() if 'page' in l)
print(len(d),len(d.get_toc()),sum(len(p.get_links()) for p in d))
