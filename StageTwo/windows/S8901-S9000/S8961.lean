import Direct300.Schedule

namespace Direct300.S8961

def slice : Slice := ⟨30758701184, 30761980243, 104328604959, 104340248909, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204942 := by decide +kernel

def plan : Schedule 30758701184 30761980243 104328604959 104340248909 :=
  .leaf slice bounds.1

end Direct300.S8961
