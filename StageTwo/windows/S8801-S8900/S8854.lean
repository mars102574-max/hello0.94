import Direct300.Schedule

namespace Direct300.S8854

def slice : Slice := ⟨30407751003, 30411031749, 103082702373, 103094346323, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205047 := by decide +kernel

def plan : Schedule 30407751003 30411031749 103082702373 103094346323 :=
  .leaf slice bounds.1

end Direct300.S8854
