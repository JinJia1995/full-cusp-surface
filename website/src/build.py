"""Generate HTML and discovery metadata from local assets. No upload or deployment."""
import argparse,html,json,re
from pathlib import Path
from urllib.parse import urlparse
s=Path(__file__).resolve().parent
out=s.parent/'dist'
p=argparse.ArgumentParser()
p.add_argument('--base',required=True,help='HTTPS site directory, including any path prefix')
p.add_argument('--public',action='store_true',help='Generate indexable HTML for the agreed public URL')
p.add_argument('--archived-pdf',required=True,help='Commit permalink for the PDF shown by the reader')
a=p.parse_args()
base=a.base.rstrip('/')+'/'
parsed=urlparse(base)
if parsed.scheme!='https' or not parsed.hostname or parsed.query or parsed.fragment or parsed.username:raise ValueError('Expected an HTTPS directory')
public=a.public
esc=html.escape
bib=(out/'Jia-Luo-2026.bib').read_text()
# The paper shown by the reader and the preferred reference have distinct URLs.
permalink = a.archived_pdf
repo, path = permalink.split('/blob/')
short = path[:7]
fname = path.rsplit('/',1)[1]

def field(name):
    match = re.search(r'^\s*'+name+r'\s*=\s*\{(.+?)\}\s*,?\s*$', bib, re.M | re.I)
    if not match:
        raise ValueError(f'Missing braced BibTeX field {name}')
    return match[1]

title = field('title')
if title.startswith('{') and title.endswith('}'):
    title = title[1:-1]
year = field('year')
if not re.fullmatch(r'[0-9]{4}', year):
    raise ValueError('Expected a four-digit citation year')
citation_url = field('url')
label = 'Preprint'
arxiv_id = None
if citation_url != permalink:
    found = re.fullmatch(r'https://arxiv\.org/abs/([0-9]{4}\.[0-9]{5}(?:v[1-9][0-9]*)?)', citation_url)
    if not found or field('eprint') != found[1]:
        raise ValueError('Use the recorded PDF or the matching arXiv abstract URL and eprint')
    arxiv_id = found[1]
    label = 'arXiv:' + arxiv_id
if citation_url not in (out/'CITATION.cff').read_text().split('preferred-citation:')[-1]:
    raise ValueError('Check the preferred citation in CITATION.cff')
summary=repo+'/blob/main/summary%20of%20main%20ideas.markdown'
def link(rel,h):return '<link rel="'+rel+'" href="'+esc(h)+'">'
def meta(n,v,k='name'):return '<meta '+k+'="'+n+'" content="'+esc(str(v))+'">'
desc='Cusp formation in symmetrizable first-order hyperbolic systems near plane symmetry, including intermediate families and slow magnetosonic waves in ideal MHD.'
topics = ['cusp formation', 'full cusp surface', 'first-order hyperbolic systems',
          'geometric blowup', 'gradient blow-up', 'plane simple waves',
          'genuine nonlinearity', 'maximal classical development']
keywords = topics + ['symmetrizable hyperbolic systems', 'amplitude coordinates',
                     'differential symmetrization', 'compressible Euler equations',
                     'ideal magnetohydrodynamics', 'slow magnetosonic waves',
                     'nonlinear Maxwell equations', 'nonlinear elasticity']
topics_zh = ['尖点形成', '完整尖点曲面', '一阶双曲系统', '几何爆破', '梯度爆破',
             '平面简单波', '真正非线性', '最大经典发展']
scTitle='Cusp Formation in General First-Order Hyperbolic Systems'
def head(zh):
 t='一般一阶双曲系统中完整尖点曲面的形成' if zh else scTitle
 d='研究三维可对称化一阶双曲系统中的尖点形成。平面简单波受到小扰动后，不同横向位置可以同时或先后形成尖点，这些尖点组成一张完整曲面。应用包括可压缩 Euler 方程、理想磁流体、非线性电磁波和弹性波。' if zh else desc
 url=base+('zh.html' if zh else '')
 tags=['<title>'+esc(t)+'</title>',meta('description',d),meta('robots','index,follow' if public else 'noindex,nofollow,noarchive,nosnippet,noimageindex'),link('canonical',url),meta('author','Jin Jia, Tao Luo')]
 tags.append(meta('keywords', '，'.join(topics_zh) if zh else ', '.join(keywords)))
 tags+=[f'<link rel="alternate" hreflang="{lang}" href="{esc(base+suffix)}">' for lang,suffix in [('en',''),('zh-Hans','zh.html'),('x-default','')]]
 tags += [meta('og:'+k,v,'property') for k,v in [('type','article'),('title',t if zh else title),('description',d),('url',url),('locale','zh_CN' if zh else 'en_US')]]
 if public:
  alt = '首次尖点同时出现在康托集上' if zh else 'Simultaneous first cusps on a Cantor set'
  tags.extend(meta('og:'+key,value,'property') for key,value in [
   ('image',base+'Cantor_First_Contact.png'),('image:alt',alt),
   ('image:width',1600),('image:height',1000)])
  tags.append(meta('twitter:card','summary_large_image'))
 if not zh:
  tags.extend([meta(k,v) for k,v in [('citation_title',title),('citation_author','Jin Jia'),('citation_author_institution','Hunan University'),('citation_author','Tao Luo'),('citation_author_institution','City University of Hong Kong'),('citation_publication_date',year),('citation_language','en'),('citation_abstract_html_url',base),('citation_firstpage',1),('citation_lastpage',255),('citation_pdf_url',base+'paper.pdf'),('citation_keywords','; '.join(keywords)),('DC.subject','MSC 2020: 35L67'),('DC.type','Text'),('DC.title',title),('DC.creator','Jin Jia'),('DC.creator','Tao Luo'),('DC.date',year)]])
  tags+= [link('alternate',base+'paper.pdf').replace('rel="alternate"','rel="alternate" type="application/pdf"'),link('alternate',base+'Jia-Luo-2026.bib').replace('rel="alternate"','rel="alternate" type="application/x-bibtex"')]
  schema={'@context':'https://schema.org','@type':'ScholarlyArticle','name':title,'headline':title,'author':[{'@type':'Person','name':f+' '+l,'givenName':f,'familyName':l,'affiliation':{'@type':'CollegeOrUniversity','name':u}} for f,l,u in [('Jin','Jia','Hunan University'),('Tao','Luo','City University of Hong Kong')]],'dateCreated':'2026','url':base,'mainEntityOfPage':base,'creativeWorkStatus':'Preprint','inLanguage':'en','keywords':keywords,'description':d,'version':short,'encoding':{'@type':'MediaObject','encodingFormat':'application/pdf','contentUrl':base+'paper.pdf'},'isAccessibleForFree':public,'pagination':'1–255','about':{'@type':'DefinedTerm','termCode':'35L67','inDefinedTermSet':'Mathematics Subject Classification 2020'},'isRelatedTo':{'@type':'SoftwareSourceCode','codeRepository':repo,'programmingLanguage':'Lean 4'}}
  if public:schema.update(datePublished=year, image=base+'Cantor_First_Contact.png')
  if arxiv_id:
   tags.extend([meta('citation_arxiv_id',arxiv_id),meta('DC.identifier',citation_url)])
   schema.update(identifier=label,sameAs=citation_url)
  tags.append('<script type="application/ld+json">'+json.dumps(schema,ensure_ascii=False,indent=1)+'</script>')
 return '\n'.join(tags)


def supplement(zh, review):
    """Build each language from the same equations and chapter markers."""
    lang, other = ('zh-Hans', 'en') if zh else ('en', 'zh-Hans')
    name, alternate = ('mhd-zh.html', 'mhd.html') if zh else ('mhd.html', 'mhd-zh.html')
    title = ('从单族到四族：三维理想磁流体中的尖点形成' if zh else
             'From one family to four: magnetosonic cusp formation in ideal MHD')
    description = ('补充应用：一组初值在同一个最大经典发展上形成四张磁声尖点曲面。定义、形成定理与四族首次奇异集示意动画。' if zh else
                   'An application of the full cusp surface method to four magnetosonic families, with the formation theorem and an animation illustrating their first cusp sets.')
    tags = ['<title>' + esc(title) + '</title>', link('canonical', base + name),
            meta('description', description),
            meta('robots', 'index,follow' if public else 'noindex,nofollow,noarchive,nosnippet,noimageindex')]
    for code, page in [('en', 'mhd.html'), ('zh-Hans', 'mhd-zh.html'), ('x-default', 'mhd.html')]:
        tags.append(f'<link rel="alternate" hreflang="{code}" href="{esc(base + page)}">')
    if public:
        for key, value in [('type', 'article'), ('title', title), ('url', base + name),
                           ('description', description), ('locale', 'zh_CN' if zh else 'en_US'),
                           ('image', base + 'mhd/MHD_Four_Onset_Sets.png'),
                           ('image:width', 1600), ('image:height', 1000),
                           ('image:alt', '四族磁声波的首次奇异集示意图' if zh else
                            'Schematic comparison of the first cusp sets of the four magnetosonic families')]:
            tags.append(meta('og:' + key, value, 'property'))
    parts = dict(lang=lang, other=other, alternate=alternate, home='zh.html' if zh else './',
                 head='\n'.join(tags), icons=(s/'icons.html').read_text(), review=review, repo=repo)
    src = (s/'mhd.in').read_text()
    selected = 'zh' if zh else 'en'
    src = re.sub(r'<(en|zh)>(.*?)</\1>', lambda m: m[2] if m[1] == selected else '', src, flags=re.S)
    src = re.sub(r'@@([a-z]+)@@', lambda m: parts[m[1]], src)
    if '@@' in src or re.search(r'</?(?:en|zh)>', src):
        raise ValueError(f'Unresolved template field in {name}')
    (out/name).write_text(src)

guide=[('Previous work',3),('Characteristic geometry',10),('Amplitude coordinates',20),('Theorem 1.1',23),('Differential symmetrization',72),('Highest order energy',135),('Lower order energy',155),('Closing the estimates',174),('Changing time slices',194),('The common solution',205),('Incoming profile',212),('Maximal development',218),('Physical applications',229),('References',254)]
glinks=''.join(f'<a href="paper.pdf#page={p}" data-page="{p}" class="'+('strong' if p==23 else '')+f'"><span>{n}</span><span>{p}</span></a>' for n,p in guide)
apps=[('Full compressible Euler equations','Acoustic','Pressure',234),('Ideal magnetohydrodynamics (MHD)','Slow magnetosonic','Gas pressure',239),('Nonlinear Maxwell equations in a Kerr dielectric','Slower polarization','Electric displacement <b><i>D</i></b><sub>2</sub>',242),('Nonlinear elasticity in a compressible neo-Hookean solid','Compressional','Volume ratio det <i>F</i>',246)]
rows=''.join(f'<tr><th scope="row"><a data-page="{p}" href="paper.pdf#page={p}">{sys}</a></th><td data-label="Wave">{w}</td><td data-label="Cusp in">{q}</td><td><a data-page="{p}" href="paper.pdf#page={p}">A.{i+1} · p. {p}</a></td></tr>'for i,(sys,w,q,p) in enumerate(apps))
for zh in [False,True]:
 name='zh' if zh else 'index'
 src=(s/(name+'.in')).read_text()
 review='' if public else '<span class="private"><svg aria-hidden="true"><use href="#lock"/></svg>'+('内部审阅' if zh else 'Private review')+'</span>'
 access='' if public else '<p class="access">'+('审阅期间，GitHub 链接仅对已经获得仓库权限的读者开放。可在本站直接阅读论文。' if zh else 'During review, GitHub links require separate repository access. The complete paper is available on this site.')+'</p>'
 parts={k:(s/(k+'.html')).read_text() for k in ['icons','dialog','figure','abstract','method']}
 citation = esc(label)
 if arxiv_id:
  citation = f'<a href="{esc(citation_url)}" rel="noreferrer">{citation}</a>'
 parts['topics'] = ' · '.join(esc(k) for k in (topics_zh if zh else topics))
 parts.update(citation=citation,year=year,citeurl=esc(citation_url),title=esc(title),head=head(zh),guide=glinks,apps=rows,review=review,access=access,short=short,file=fname,repo=repo,summary=summary,bib=esc(bib),permalink=permalink)
 src=re.sub('@@([a-z]+)@@',lambda m:parts[m[1]],src)
 assert '@@' not in src
 (out/(name+'.html')).write_text(src)
 supplement(zh, review)
(out/'Jia-Luo-2026.ris').write_bytes(('\r\n'.join(['TY  - UNPB','AU  - Jia, Jin','AU  - Luo, Tao','TI  - '+title,'PY  - '+year,'N1  - '+label,'UR  - '+citation_url,'LA  - English','ER  - ',''])).encode())
sm=out/'sitemap.xml'
if public:
 sm.write_text('<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">'+''.join('<url><loc>'+esc(base+p)+'</loc></url>' for p in ['','zh.html','paper.pdf','mhd.html','mhd-zh.html'])+'</urlset>\n')
 (out/'robots.txt').write_text('User-agent: *\nAllow: /\nSitemap: '+base+'sitemap.xml\n')
else:
 sm.unlink(missing_ok=True)
 (out/'robots.txt').write_text('User-agent: *\nDisallow: /\n')
