import Direct300.Schedule

namespace Direct300.S1332

def slice : Slice := ⟨4993930686, 4997500895, 15493693533, 15505338544, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 223139 := by decide +kernel

def plan : Schedule 4993930686 4997500895 15493693533 15505338544 :=
  .leaf slice bounds.1

end Direct300.S1332
