import Direct300.Schedule

namespace Direct300.S8014

def slice : Slice := ⟨27646115863, 27649410675, 93301784872, 93313428820, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205926 := by decide +kernel

def plan : Schedule 27646115863 27649410675 93301784872 93313428820 :=
  .leaf slice bounds.1

end Direct300.S8014
