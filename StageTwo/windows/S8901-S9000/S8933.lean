import Direct300.Schedule

namespace Direct300.S8933

def slice : Slice := ⟨30666881177, 30670160675, 104002574377, 104014218326, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204969 := by decide +kernel

def plan : Schedule 30666881177 30670160675 104002574377 104014218326 :=
  .leaf slice bounds.1

end Direct300.S8933
