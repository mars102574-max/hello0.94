import Direct300.Schedule

namespace Direct300.S2592

def slice : Slice := ⟨9416840528, 9420303587, 30166405412, 30178050424, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 216442 := by decide +kernel

def plan : Schedule 9416840528 9420303587 30166405412 30178050424 :=
  .leaf slice bounds.1

end Direct300.S2592
