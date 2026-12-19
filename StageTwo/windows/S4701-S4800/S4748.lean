import Direct300.Schedule

namespace Direct300.S4748

def slice : Slice := ⟨16773029593, 16776400255, 55272646113, 55284290063, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210667 := by decide +kernel

def plan : Schedule 16773029593 16776400255 55272646113 55284290063 :=
  .leaf slice bounds.1

end Direct300.S4748
