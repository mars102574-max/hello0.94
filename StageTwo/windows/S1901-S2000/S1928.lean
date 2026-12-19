import Direct300.Schedule

namespace Direct300.S1928

def slice : Slice := ⟨7102628584, 7106138485, 22434119151, 22445764160, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219369 := by decide +kernel

def plan : Schedule 7102628584 7106138485 22434119151 22445764160 :=
  .leaf slice bounds.1

end Direct300.S1928
