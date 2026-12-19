import Direct300.Schedule

namespace Direct300.S0035

def slice : Slice := ⟨156459479, 160770921, 399178552, 410873986, 11695434⟩

theorem bounds : slice.Valid ∧ slice.pages = 269466 := by decide +kernel

def plan : Schedule 156459479 160770921 399178552 410873986 :=
  .leaf slice bounds.1

end Direct300.S0035
