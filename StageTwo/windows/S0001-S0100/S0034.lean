import Direct300.Schedule

namespace Direct300.S0034

def slice : Slice := ⟨152141048, 156459479, 387483118, 399178552, 11695434⟩

theorem bounds : slice.Valid ∧ slice.pages = 269902 := by decide +kernel

def plan : Schedule 152141048 156459479 387483118 399178552 :=
  .leaf slice bounds.1

end Direct300.S0034
