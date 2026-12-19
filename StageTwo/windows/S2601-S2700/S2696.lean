import Direct300.Schedule

namespace Direct300.S2696

def slice : Slice := ⟨9776680416, 9780137340, 31377486394, 31389131404, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216058 := by decide +kernel

def plan : Schedule 9776680416 9780137340 31377486394 31389131404 :=
  .leaf slice bounds.1

end Direct300.S2696
