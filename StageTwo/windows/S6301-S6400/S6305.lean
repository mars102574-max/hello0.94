import Direct300.Schedule

namespace Direct300.S6305

def slice : Slice := ⟨21987195703, 21990524851, 73402275336, 73413919288, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208072 := by decide +kernel

def plan : Schedule 21987195703 21990524851 73402275336 73413919288 :=
  .leaf slice bounds.1

end Direct300.S6305
