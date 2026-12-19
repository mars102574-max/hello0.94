import Direct300.Schedule

namespace Direct300.S8370

def slice : Slice := ⟨28817969227, 28821257891, 97447030862, 97458674810, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205542 := by decide +kernel

def plan : Schedule 28817969227 28821257891 97447030862 97458674810 :=
  .leaf slice bounds.1

end Direct300.S8370
