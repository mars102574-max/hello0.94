import Direct300.Schedule

namespace Direct300.S2525

def slice : Slice := ⟨9184677001, 9188144155, 29386189781, 29397834790, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216698 := by decide +kernel

def plan : Schedule 9184677001 9188144155 29386189781 29397834790 :=
  .leaf slice bounds.1

end Direct300.S2525
