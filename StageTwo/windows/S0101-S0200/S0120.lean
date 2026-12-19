import Direct300.Schedule

namespace Direct300.S0120

def slice : Slice := ⟨506463792, 510483210, 1386836906, 1398485418, 11648512⟩

theorem bounds : slice.Valid ∧ slice.pages = 251214 := by decide +kernel

def plan : Schedule 506463792 510483210 1386836906 1398485418 :=
  .leaf slice bounds.1

end Direct300.S0120
