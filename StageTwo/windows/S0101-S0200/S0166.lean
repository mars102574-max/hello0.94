import Direct300.Schedule

namespace Direct300.S0166

def slice : Slice := ⟨689762254, 693714860, 1922668529, 1934317043, 11648514⟩

theorem bounds : slice.Valid ∧ slice.pages = 247038 := by decide +kernel

def plan : Schedule 689762254 693714860 1922668529 1934317043 :=
  .leaf slice bounds.1

end Direct300.S0166
