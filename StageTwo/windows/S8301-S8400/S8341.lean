import Direct300.Schedule

namespace Direct300.S8341

def slice : Slice := ⟨28722590611, 28725879766, 97109356327, 97121000278, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205573 := by decide +kernel

def plan : Schedule 28722590611 28725879766 97109356327 97121000278 :=
  .leaf slice bounds.1

end Direct300.S8341
