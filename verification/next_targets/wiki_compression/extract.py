import pyarrow.ipc as ipc, glob, os, hashlib
d=glob.glob(os.path.expanduser('~/.cache/huggingface/datasets/wikitext/wikitext-2-raw-v1/0.0.0/*/'))[0]
for s in ['train','validation','test']:
    t=ipc.open_stream(d+f'wikitext-{s}.arrow').read_all()
    x=''.join(t.column('text').to_pylist()).encode()
    open(f'data/{s}.txt','wb').write(x)
    print(s,t.num_rows,len(x),hashlib.sha256(x).hexdigest()[:16])
