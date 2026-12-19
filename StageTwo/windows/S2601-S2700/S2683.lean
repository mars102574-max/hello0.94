import Direct300.Schedule

namespace Direct300.S2683

def slice : Slice := ⟨9731735140, 9735192816, 31226101272, 31237746281, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216105 := by decide +kernel

def plan : Schedule 9731735140 9735192816 31226101272 31237746281 :=
  .leaf slice bounds.1

end Direct300.S2683
