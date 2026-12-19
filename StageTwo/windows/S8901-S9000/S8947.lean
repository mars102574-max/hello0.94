import Direct300.Schedule

namespace Direct300.S8947

def slice : Slice := ⟨30712792719, 30716071997, 104165589670, 104177233618, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204955 := by decide +kernel

def plan : Schedule 30712792719 30716071997 104165589670 104177233618 :=
  .leaf slice bounds.1

end Direct300.S8947
