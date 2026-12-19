import Direct300.Schedule

namespace Direct300.S9396

def slice : Slice := ⟨32183638064, 32186910481, 109393722949, 109405366899, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204527 := by decide +kernel

def plan : Schedule 32183638064 32186910481 109393722949 109405366899 :=
  .leaf slice bounds.1

end Direct300.S9396
