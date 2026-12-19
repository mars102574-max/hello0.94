import Direct300.Schedule

namespace Direct300.S7713

def slice : Slice := ⟨26653562465, 26656862711, 89796956100, 89808600049, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206266 := by decide +kernel

def plan : Schedule 26653562465 26656862711 89796956100 89808600049 :=
  .leaf slice bounds.1

end Direct300.S7713
