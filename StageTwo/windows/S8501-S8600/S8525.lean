import Direct300.Schedule

namespace Direct300.S8525

def slice : Slice := ⟨29327512209, 29330798284, 99251843019, 99263486967, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205380 := by decide +kernel

def plan : Schedule 29327512209 29330798284 99251843019 99263486967 :=
  .leaf slice bounds.1

end Direct300.S8525
