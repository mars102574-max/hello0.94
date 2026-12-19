import Direct300.Schedule

namespace Direct300.S9327

def slice : Slice := ⟨31957805256, 31961078704, 108590290440, 108601934391, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204591 := by decide +kernel

def plan : Schedule 31957805256 31961078704 108590290440 108601934391 :=
  .leaf slice bounds.1

end Direct300.S9327
