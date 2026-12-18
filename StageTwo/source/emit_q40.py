"""Specialize the window certificate for the direct Q40 stencil proof.

Q40 does not inherit any of the unmodified Q30 coarse checks. Coarse
brackets use the same verified grid-sample mechanism as touching pairs,
with zero displacement. Every other accepted pair uses two sinc stencils.
"""
import re


def cut(s, start, end, replacement=""):
    i=s.index(start)
    j=s.index(end,i)
    return s[:i]+replacement+s[j:]


def emit_q40(files, prefix):
    result=[]
    for f in files:
        if f.stem=="P3":
            f.unlink()
            continue
        s=f.read_text()
        s=s.replace("import Opt.OSFFTChunkedKernel","import Psi094.Q40.Kernel")
        s=s.replace("import Opt.OSFFTV4Kernel","import Psi094.Q40.Kernel")
        s=s.replace("import Opt.OSFFTV4Bridge","import Psi094.Q40.Grid")
        s=s.replace(f"import {prefix}.P3",f"import {prefix}.Phase3Base\nimport Psi094.Q40.Grid")
        s=s.replace(f" Generated.{prefix}.P3 "," ")
        s=re.sub(r"\bButhe\.StageTwo\.Opt\.(?:OSChunkedBridge|OSChunked|OSV4Bridge|OSV4|OSV53P3|OSV53Bridge)\b *","",s)
        s=s.replace("namespace Generated.","namespace Generated.",1)
        s=s.replace("open Buthe.StageTwo.Opt.OSKernel","open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel")
        if f.stem=="SincTuring":
            s=s.replace("open Buthe.StageTwo.FastStage2","open _root_.Psi094.Q40 Buthe.StageTwo.FastStage2")
            s=s.replace("checkGridStencilsOSFFT cert","_root_.Psi094.Q40.checkGridStencilsOSFFT cert")
        if f.stem=="ClosedWindow":
            s=cut(s,"private theorem hCertValid","private theorem hLogNu")
            s=cut(s,"private theorem hV53Guards","private theorem hGridStencils")
            s=s.replace("checkGridStencilsOSFFT_sound ","_root_.Psi094.Q40.checkGridStencilsOSFFT_sound ")
            s=s.replace("(pbSpec_of_sieveDirectFull ","(_root_.Psi094.Q40.pbSpec_of_sieveDirectFull ")
            for parity,nxt in (("Even","Odd"),("Odd","Coarse")):
                s=cut(s,"  have h"+parity+" :=","private theorem hAll"+nxt+"Gains",
                      "  intro g hg\n  exact False.elim (List.not_mem_nil hg)\n\n")
        for a,b in (("PackBundle","PackBundle40"),("OrderPackState","OrderPackState40"),
                    ("KRON_SLOT","KRON40_SLOT"),("KRON_MASK264","KRON40_MASK324"),
                    ("buildBluesteinCore","buildBluesteinCore40")):
            s=re.sub(r"\b"+a+r"\b",b,s)
        s=re.sub(r"(?m)^open\s*$","",s)
        s=re.sub(r" +\n","\n",s)
        assert not re.search(r'\b(?:p3_v53_ok|p3_v53_odd_ok|V53CertGuards|KRON_SLOT|KRON_MASK264)\b',s)
        f.write_text(s)
        result.append(f)
    return result
