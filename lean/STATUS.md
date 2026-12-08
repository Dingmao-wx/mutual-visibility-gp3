# Lean 形式化状态

版本为 Lean 4.19.0。本目录的主命题使用有限顶点类型 Fin n。一般位置约束用任意四个互异顶点无法同时满足四组严格三角不等式表示。八点互可见用八个互异标记点及逐对避让最短路表示。

## 已核验的演绎证明

| 文件 | 定理或覆盖范围 |
| --- | --- |
| [VisibilityGraph.lean](VisibilityGraph.lean) | 简单无向图、行走距离、互可见的子集封闭性、孤立三角形条件下的最大度三归约。 |
| [Assembly.lean](Assembly.lean) | 最小反例存在、有限顶点计数、三角形分量大小至多三推出孤立性；组合定理 assemble 显式接收三个尚待完成的图论前提。 |
| [ShortestRoutes.lean](ShortestRoutes.lean) | 最短路无重顶点，避让路内部顶点与标记集不相交。八个标记中存在距离至少五的一对时，图阶至少十二。另直接排除了至多八阶的见证。 |
| [MarkedRouteModel.lean](MarkedRouteModel.lean) | 三点共线的最短路与距离定义等价；有四点时必有距离等式；局部标记直径模型中的辅助点和路段距离条件。 |
| [TriangleAnchor.lean](TriangleAnchor.lean) · [PathCover.lean](PathCover.lean) | 等距禁例、单角距离和最短路唯一性。三个单角类覆盖所有标记时，互可见集大小至多六。 |
| [NeighborhoodBound.lean](NeighborhoodBound.lean) · [NearCompleteNeighborhood.lean](NearCompleteNeighborhood.lean) | 一般位置数至多三推出最大度至多六。包含两组三点独立集、且跨组至多缺一条边的邻域强制中心的离心率至多二。 |
| [Leaves.lean](Leaves.lean) | 一般位置数至多三时没有四个不同的叶点。 |
| [TriangleSeedModel.lean](TriangleSeedModel.lean) · [Prism.lean](Prism.lean) | 实现六点距离表的图满足种子检查，三个外邻距离的排序结果限于六类。三项均为一时，三棱柱的六个顶点因次三次条件覆盖连通图，故该分支无八点见证。 |
| [SharpSeven.lean](SharpSeven.lean) | 在同一图定义下，显式八顶点图的 \(\operatorname{gp}=3,\mu=7\)。 |

已有的有限距离枚举、算术引理与 LRAT 检查器一并收录。原始 34 份证书均有历史 Lean 验证记录。新归档复核了所有文件的 SHA-256。新一轮重放的分支以验证日志为准。

## 尚待闭合的全局依赖

| 前提 | 书面证明位置 | Lean 缺口 |
| --- | --- | --- |
| triangle | S1 | 二分及非二分的两个无三角形分支，主要是最短圈与全图路径结构。 |
| small_components | S2–S5 | 将实际图编码为证书中的确切 CNF 并传递不可满足性；五度顶点排除、三角剖分圆盘与路径平方归约；逐一把五点及四点局部距离检查接到全图拓扑。 |
| subcubic_case | S6 | 双角路径的存在、唯一性与首点前驱；把六点距离检查接到各任意阶分支及最终路径计数。 |

因此全局定理目前只有书面与计算相结合的证明。Assembly.lean 的组合定理仍带上述三个前提。端到端验收要求在同一套定义下证明这三个前提，得到仅依赖 G 的连通性及一般位置约束的定理，并核验公理依赖。新增模块没有声明自定义公理，也没有用占位证明关闭未完成分支。

运行说明见 [实验复现](../experiments/README.md)。
