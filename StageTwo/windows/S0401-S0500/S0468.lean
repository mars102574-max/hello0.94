import Direct300.Schedule

namespace Direct300.S0468

def slice : Slice := ⟨1848268181, 1852016047, 5441872289, 5453504259, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 234242 := by decide +kernel

def plan : Schedule 1848268181 1852016047 5441872289 5453504259 :=
  .leaf slice bounds.1

end Direct300.S0468
