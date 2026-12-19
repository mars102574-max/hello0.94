import Direct300.Schedule

namespace Direct300.S8061

def slice : Slice := ⟨27800952973, 27804246957, 93849050493, 93860694442, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205874 := by decide +kernel

def plan : Schedule 27800952973 27804246957 93849050493 93860694442 :=
  .leaf slice bounds.1

end Direct300.S8061
