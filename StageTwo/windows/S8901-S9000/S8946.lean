import Direct300.Schedule

namespace Direct300.S8946

def slice : Slice := ⟨30709513425, 30712792719, 104153945719, 104165589670, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204956 := by decide +kernel

def plan : Schedule 30709513425 30712792719 104153945719 104165589670 :=
  .leaf slice bounds.1

end Direct300.S8946
