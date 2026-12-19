import Direct300.Schedule

namespace Direct300.S0386

def slice : Slice := ⟨1539377045, 1543169551, 4487598033, 4499258301, 11660268⟩

theorem bounds : slice.Valid ∧ slice.pages = 237032 := by decide +kernel

def plan : Schedule 1539377045 1543169551 4487598033 4499258301 :=
  .leaf slice bounds.1

end Direct300.S0386
